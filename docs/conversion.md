# Converted DynaCert 1 examples (`examples/converted/`)

`examples/converted/<Model>/` holds DynaCert 1's annotated examples rewritten as ordinary
DynaCert 2 inputs: the plant (`<File>.mo`, the original with every `__Dynacert(...)` annotation
removed), the assumptions (`<Model>Envelope.mo`, `DynaCert.Assume` blocks around the plant) and
the guarantees (`<Model>Guarantees.mo`, `extends <Model>Envelope;` plus one
`DynaCert.Guarantee.Bound` per certified output). Each directory's `PROVENANCE.md` lists the
source file, every annotation read, the block it became and where each limit came from (the
DynaCert 1 certified bound, or a placeholder).

They were produced once (2026-11) by DynaCert 2's spec converter,
`python -m dynacert.convert ../dynacert/examples examples/converted --check --omc`, which
compiled the annotated sources with rumoca and checked each result round-trips to the same
assumption set, guarantee targets and horizon. They are now maintained as ordinary examples.

The converter is retired (2026-12): rumoca no longer carries vendor annotations, and DynaCert 2
reads specs only from spec models (`DynaCert.Assume`/`DynaCert.Guarantee` blocks, recognized by
class provenance). Its code (`python/dynacert/convert/`, `python/tests/test_convert.py`) and the
full description of the mapping remain in git history (`git log -- python/dynacert/convert`).
