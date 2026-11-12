"""The plain-language report (D13): one PDF per record. See docs/cli.md (`dynacert report`)."""

from .pdf import latex, render
from .text import assumption, assumptions_sentence, guarantee, to_latex, to_text

__all__ = ["assumption", "assumptions_sentence", "guarantee", "latex", "render", "to_latex",
           "to_text"]
