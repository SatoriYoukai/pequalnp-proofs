# Exact circuit sizes from accepted six-input results

Each result starts from a six-input function with an accepted exact circuit size. A seven-input target reduces to this function, up to input permutation and optional Boolean duality, when one essential input is fixed to its neutral value. The restriction eliminates at least one gate. Permuting inputs or taking the Boolean dual preserves size. To implement the dual, exchange AND and OR and keep NOT, which computes the output complement on complemented inputs. The stored witness meets the resulting lower bound with one additional gate. It either combines the new input with the core output or combines it with a core input before the core circuit.

The Python verifier exhaustively checks the restriction, permutation or duality, one-gate reconstruction, and seven-input witness. The exact six-input bounds come from the linked upstream Lean theorems. The seven-input lifts are computationally checked deductions using those theorems.

~~~sh
python accepted-core-lifts/verify_lifts.py
~~~

For provenance checking, save the linked Lean files in one directory with the filenames listed below and pass that directory as `--source-dir`. The verifier checks the source SHA-256 digest and the table and exact size declared by each theorem. To validate the upstream proofs in Lean, use the corresponding upstream checkout.

The full numerical records and source SHA-256 digests are in [cases.json](cases.json). The decimal table integers in that file need a JSON reader that supports arbitrarily large integers, such as Python's standard library reader.

| Seven-input desk ID | Exact size | Accepted six-input theorem |
| --- | ---: | --- |
| L-meta-111932 | 12 | [V_meta_77803__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77803__k11.lean) |
| L-meta-111954 | 11 | [V_meta_76986__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76986__k10.lean) |
| L-meta-112166 | 11 | [V_meta_77191__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77191__k10.lean) |
| L-meta-112234 | 11 | [V_meta_77038__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77038__k10.lean) |
| L-meta-112363 | 11 | [V_meta_77557__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77557__k10.lean) |
| L-meta-112383 | 11 | [V_meta_77834__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77834__k10.lean) |
| L-meta-112405 | 11 | [V_meta_77557__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77557__k10.lean) |
| L-meta-112436 | 11 | [V_meta_77557__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77557__k10.lean) |
| L-meta-112965 | 11 | [V_meta_77735__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77735__k10.lean) |
| L-meta-112999 | 12 | [V_meta_77593__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77593__k11.lean) |
| L-meta-113053 | 11 | [V_meta_76667__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76667__k10.lean) |
| L-meta-113075 | 11 | [V_meta_76962__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76962__k10.lean) |
| L-meta-113122 | 11 | [V_meta_77051__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77051__k10.lean) |
| L-meta-113220 | 11 | [V_meta_77321__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77321__k10.lean) |
| L-meta-113241 | 11 | [V_meta_75908__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_75908__k10.lean) |
| L-meta-114029 | 11 | [V_meta_77062__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77062__k10.lean) |
| L-meta-114065 | 11 | [V_meta_77727__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77727__k10.lean) |
| L-meta-114094 | 11 | [V_meta_77038__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77038__k10.lean) |
| L-meta-114200 | 11 | [V_meta_76667__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76667__k10.lean) |
| L-meta-114204 | 11 | [V_meta_77821__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77821__k10.lean) |
| L-meta-114206 | 11 | [V_meta_77191__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77191__k10.lean) |
