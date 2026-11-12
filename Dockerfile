# DynaCert 2 reproducible environment: pinned Lean, Mathlib, gnc_lean, rumoca and Python deps.
# docs/reproducibility.md explains every pin and how to rebuild.
#
# rumoca: DynaCert's Lean target needs a locally built rumoca whose commits are not on a public
# remote yet, so the image copies pinned binaries instead of building rumoca from source.
# Stage them into the build context first (sha256 pins are checked below and by scripts/ci.sh):
#
#   mkdir -p .docker-stage/rumoca
#   cp ../rumoca/lean_target/rumoca-dynacert-pinned ~/.cargo/bin/rumoca .docker-stage/rumoca/
#   cp -r ../rumoca/rumoca-dynacert/examples/codegen .docker-stage/rumoca/targets
#   docker build --target deps -t dynacert2:deps .          # downloads only
#   flock ~/.cache/dynacert-lean.lock docker build --memory 8g --memory-swap 8g -t dynacert2 .
#   docker run --rm -it dynacert2 scripts/ci.sh
FROM ubuntu:24.04 AS deps

ARG ELAN_VERSION=v4.2.4

ENV DEBIAN_FRONTEND=noninteractive \
    LANG=C.UTF-8 \
    PIP_NO_CACHE_DIR=1 \
    PIP_BREAK_SYSTEM_PACKAGES=1

RUN apt-get update && apt-get install -y --no-install-recommends \
        ca-certificates curl git util-linux python3 python3-pip python3-venv \
        libudev1 liblzma5 libcap2 \
    && rm -rf /var/lib/apt/lists/*

# ---- Python (versions as on the development machine, Python 3.12) ----------------------
RUN python3 -m pip install \
        numpy==1.26.4 scipy==1.15.1 sympy==1.13.3 cvxpy==1.6.0 pytest==7.4.4 rumoca==0.10.3

# ---- Lean: elan pinned by release, toolchain by lean/lean-toolchain ----------------------
RUN useradd -m -s /bin/bash dynacert
USER dynacert
ENV PATH=/home/dynacert/.elan/bin:$PATH
RUN curl -sSfL "https://github.com/leanprover/elan/releases/download/${ELAN_VERSION}/elan-x86_64-unknown-linux-gnu.tar.gz" \
        | tar -xz -C /tmp \
    && /tmp/elan-init -y --default-toolchain none \
    && rm -f /tmp/elan-init

WORKDIR /home/dynacert/dynacert2
COPY --chown=dynacert lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json lean/
RUN cd lean && elan toolchain install "$(cat lean-toolchain)"

# ---- Mathlib and the other packages at the lake-manifest.json revisions ------------------
# `lake exe cache get` downloads Mathlib's prebuilt .olean files for the pinned commit; gnc_lean
# has no cache and is compiled from source with the library below.
RUN cd lean && lake exe cache get

# Everything above is downloads only; `docker build --target deps .` stops here (no Lean
# compilation), so it can run without holding the machine's Lean lock.
FROM deps AS final
ARG RUMOCA_LEAN_SHA256=0f447043e00aebc42ebbaf59e84019d800ea3d11737ae49b3ab2f79968752e30
ARG RUMOCA_CLI_SHA256=b02ebde7bb201e4b1897bef0da3369a8cbfa7ab73e9b1083e0c544308d9c4e36

# ---- rumoca (pinned binaries + DynaCert's lean_dae/sympy_dae templates) ---------------------------
USER root
COPY .docker-stage/rumoca/rumoca-dynacert-pinned .docker-stage/rumoca/rumoca /opt/rumoca/bin/
COPY .docker-stage/rumoca/targets /opt/rumoca/targets
# Python packages for the report, validators and record schema (kept out of the deps stage so
# adding one does not invalidate the Mathlib download layer).
RUN python3 -m pip install matplotlib==3.10.1 casadi==3.7.2 jsonschema==4.23.0
RUN echo "${RUMOCA_LEAN_SHA256}  /opt/rumoca/bin/rumoca-dynacert-pinned" | sha256sum -c - \
    && echo "${RUMOCA_CLI_SHA256}  /opt/rumoca/bin/rumoca" | sha256sum -c - \
    && chmod 755 /opt/rumoca/bin/*
USER dynacert
ENV DYNACERT_RUMOCA=/opt/rumoca/bin/rumoca-dynacert-pinned \
    DYNACERT_TARGETS=/opt/rumoca/targets \
    DYNACERT_RUMOCA_CLI=/opt/rumoca/bin/rumoca \
    DYNACERT_PYTHON=/usr/bin/python3 \
    PATH=/opt/rumoca/bin:/home/dynacert/.elan/bin:$PATH \
    LEAN_NUM_THREADS=3

# ---- the DynaCert Lean library -------------------------------------------------------------
COPY --chown=dynacert lean/ lean/
COPY --chown=dynacert scripts/ scripts/
RUN scripts/lean-capped.sh bash -c "cd lean && lake build Dynacert Rumoca"

# ---- the rest of the repository -------------------------------------------------------------
COPY --chown=dynacert . .
CMD ["scripts/ci.sh"]
