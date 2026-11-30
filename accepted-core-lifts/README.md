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
| L-meta-111943 | 11 | [V_meta_76798__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76798__k10.lean) |
| L-meta-111954 | 11 | [V_meta_76986__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76986__k10.lean) |
| L-meta-111956 | 11 | [V_meta_77078__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77078__k10.lean) |
| L-meta-112166 | 11 | [V_meta_77191__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77191__k10.lean) |
| L-meta-112183 | 11 | [V_meta_77024__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77024__k10.lean) |
| L-meta-112234 | 11 | [V_meta_77038__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77038__k10.lean) |
| L-meta-112238 | 11 | [V_meta_77020__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77020__k10.lean) |
| L-meta-112240 | 11 | [V_meta_77400__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77400__k10.lean) |
| L-meta-112242 | 11 | [V_meta_77152__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77152__k10.lean) |
| L-meta-112276 | 11 | [V_meta_77498__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77498__k10.lean) |
| L-meta-112303 | 11 | [V_meta_77559__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77559__k10.lean) |
| L-meta-112345 | 11 | [V_meta_77476__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77476__k10.lean) |
| L-meta-112352 | 11 | [V_meta_77576__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77576__k10.lean) |
| L-meta-112353 | 11 | [V_meta_75828__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_75828__k10.lean) |
| L-meta-112355 | 11 | [V_meta_77155__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77155__k10.lean) |
| L-meta-112363 | 11 | [V_meta_77557__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77557__k10.lean) |
| L-meta-112377 | 11 | [V_meta_76803__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76803__k10.lean) |
| L-meta-112383 | 11 | [V_meta_77834__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77834__k10.lean) |
| L-meta-112405 | 11 | [V_meta_77557__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77557__k10.lean) |
| L-meta-112412 | 11 | [V_meta_77856__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77856__k10.lean) |
| L-meta-112430 | 11 | [V_meta_9966__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_9966__k10.lean) |
| L-meta-112436 | 11 | [V_meta_77557__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77557__k10.lean) |
| L-meta-112629 | 12 | [V_meta_77182__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77182__k11.lean) |
| L-meta-112641 | 11 | [V_meta_76803__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76803__k10.lean) |
| L-meta-112664 | 12 | [V_meta_77182__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77182__k11.lean) |
| L-meta-112788 | 12 | [V_meta_77182__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77182__k11.lean) |
| L-meta-112934 | 11 | [V_meta_77233__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77233__k10.lean) |
| L-meta-112965 | 11 | [V_meta_77735__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77735__k10.lean) |
| L-meta-112999 | 12 | [V_meta_77593__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77593__k11.lean) |
| L-meta-113021 | 11 | [V_meta_76672__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76672__k10.lean) |
| L-meta-113053 | 11 | [V_meta_76667__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76667__k10.lean) |
| L-meta-113054 | 11 | [V_meta_76657__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76657__k10.lean) |
| L-meta-113075 | 11 | [V_meta_76962__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76962__k10.lean) |
| L-meta-113084 | 11 | [V_meta_77326__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77326__k10.lean) |
| L-meta-113122 | 11 | [V_meta_77051__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77051__k10.lean) |
| L-meta-113134 | 11 | [V_meta_78066__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_78066__k10.lean) |
| L-meta-113220 | 11 | [V_meta_77321__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77321__k10.lean) |
| L-meta-113241 | 11 | [V_meta_75908__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_75908__k10.lean) |
| L-meta-113312 | 11 | [V_meta_76871__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76871__k10.lean) |
| L-meta-113324 | 12 | [V_meta_78615__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_78615__k11.lean) |
| L-meta-113437 | 11 | [V_meta_9955__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_9955__k10.lean) |
| L-meta-113513 | 11 | [V_meta_77755__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77755__k10.lean) |
| L-meta-113586 | 11 | [V_meta_77261__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77261__k10.lean) |
| L-meta-113652 | 11 | [V_meta_76883__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76883__k10.lean) |
| L-meta-113653 | 11 | [V_meta_75918__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_75918__k10.lean) |
| L-meta-113705 | 11 | [V_meta_78001__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_78001__k10.lean) |
| L-meta-113847 | 12 | [V_meta_77182__k11.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77182__k11.lean) |
| L-meta-113958 | 11 | [V_meta_77400__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77400__k10.lean) |
| L-meta-114029 | 11 | [V_meta_77062__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77062__k10.lean) |
| L-meta-114035 | 11 | [V_meta_77058__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77058__k10.lean) |
| L-meta-114044 | 11 | [V_meta_76798__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76798__k10.lean) |
| L-meta-114065 | 11 | [V_meta_77727__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77727__k10.lean) |
| L-meta-114067 | 11 | [V_meta_77734__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77734__k10.lean) |
| L-meta-114069 | 11 | [V_meta_78033__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_78033__k10.lean) |
| L-meta-114092 | 11 | [V_meta_77596__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77596__k10.lean) |
| L-meta-114094 | 11 | [V_meta_77038__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77038__k10.lean) |
| L-meta-114200 | 11 | [V_meta_76667__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_76667__k10.lean) |
| L-meta-114204 | 11 | [V_meta_77821__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77821__k10.lean) |
| L-meta-114206 | 11 | [V_meta_77191__k10.lean](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_77191__k10.lean) |
