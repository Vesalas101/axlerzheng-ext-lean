/-
# AxlerZhengPaper

Root module. Importing `AxlerZhengPaper` must pull in the headline theorem, so that
`import AxlerZhengPaper` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import AxlerZhengPaper.Model.Theorem
import AxlerZhengPaper.Model.ClosureTheorem

/-
Modules that `Model.Theorem` does not reach. Imported here so that a bare
`lake build` compiles and checks every proved file: the earlier conditional
sufficiency route and Lemma B's Schur tails, the compact-closure sanity check,
Lemma B's star-subalgebra and the Corollary, and the non-vacuity example.
-/
import AxlerZhengPaper.Analysis.BerezinToCompactProof
import AxlerZhengPaper.Analysis.CompactClosureProof
import AxlerZhengPaper.Analysis.CorollaryAlgebra
import AxlerZhengPaper.Analysis.LemmaALocalVanishing
import AxlerZhengPaper.Analysis.LemmaBAlgebra
import AxlerZhengPaper.Analysis.LemmaBSchurTails
import AxlerZhengPaper.Analysis.Example
