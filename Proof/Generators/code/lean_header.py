"""The two comment lines at the top of every Lean module of the proof."""


def header(name):
    module = name.removesuffix(".lean")
    return (f"-- Module STEMProofs.DDTResearch.{module}, part of the Lean proof described in README.md.\n"
            "-- Author: Hubert Kołcz. Licence: MIT, see the file LICENSE.\n")
