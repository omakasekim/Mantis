# Bundles

A bundle is a folder with a proof and everything somebody else needs to check it. `mantis bundle` makes one from the last run
that has a proof, from `--run ID`, or from a candidate of your own with `--candidate FOLDER`. The candidate is checked again
while the bundle is made; there is no bundle without a proof.

| File | What it is |
| --- | --- |
| `spec/` | The specification, as it was approved |
| `candidate/` | The code and its proof. If the code is given, it is in `spec/`, and here is what the proof needs beside it, if anything |
| `evidence/` | What the checker was given and said, in the checker's own language |
| `manifest.json` | The audit: hashes, obligations, axioms, assumptions, trusted programs with versions and hashes |
| `report.md`, `report.html` | The result for people |
| `README.md` | What this is and how to check it, for somebody who has never heard of Mantis |
| `approval.json` | Who approved the specification, when, and its hash. Missing for a task without approval |
| `transcript/` | What the agents were asked and answered. Left out with `--no-transcript` |

Look through `transcript/` before you publish a bundle: your hints and everything your agents wrote are in it.

## Checking one

```sh
mantis recheck --task-hash HASH proof.mantis     # you know the hash of what was to be proved
mantis recheck --spec my/spec proof.mantis       # you have your own copy of the specification
mantis recheck proof.mantis                      # shows the specification: read it, then decide
```

| Exit status | Meaning |
| --- | --- |
| 0 | Proved here and now, and it is the task you expect |
| 1 | Something is wrong, and it says what |
| 2 | It could not be checked, for example because the backend is not installed |
| 3 | Proved here and now; whether it is the right claim, you have to say |

A recheck looks at the hashes of all files, whether there are files too many or too few, whether the specification makes
sense, and lets the checker decide again. An axiom that is found but not named in the manifest is an error. Another version of
a checker is not, but it is mentioned.

**Without Mantis**: the field `recheck` in the manifest is a command that checks the files in `evidence/` with the checker
alone, and `README.md` in the bundle shows it. It believes that those files say the same as `spec/` and `candidate/`; they are
short enough to compare.

## The manifest

`mantis_bundle` is the version of the format (1). A reader must refuse versions it does not know. There are no times in it,
and nothing about the computer but versions and hashes of the programs, so the same proof checked by the same programs gives
the same manifest.

`task_hash` is the SHA-256 of the JSON array `["mantis task 1", {"task": {"name", "backend", "spec", "notes"}, "axioms"}]`,
without spaces, with the fields in this order and the files in `spec` sorted by path. `candidate_hash` is
the SHA-256 of the paths and texts of the files, sorted by path, each with its length in bytes before it (8 bytes, the lowest
first). `files` has the SHA-256 of every other file of the bundle.
