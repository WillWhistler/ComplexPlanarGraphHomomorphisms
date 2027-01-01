module

public import SymPlGH.Evaluation.Odd.Record.LiftedDiagram
public import SymPlGH.Evaluation.Odd.Record.LeftLinear
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup

/-!
# The twisted record

Lemma 13.27 (the resolution `Π_g = π_g^* π_g` of `R ⊗ R`), read in the labelled frame of
Section 14 in global coordinates: a node of twist `t` reads the resolution through the
twist `A_t` of the copies, `Π^t_g = (1 ⊗ A_t)^* Π_g (1 ⊗ A_t)`; its list is `α_g A_t`.

The twist laws (`TwistLaws`), the twisted resolution (`twistedResolution`, `twistedResolution_complete`), the stored
lists (`storedList`, `storedList_mul`), the passing of a matrix on the reference through the passages of a word
(`PassesAt`, `passesAt_wordPassageAt`, `RefPassage.cinv_passesAt`) and the twisted letters (`TwistsLetters`,
`passesAt_twistLetter`, `wordPassageAt_twist`) are stated with the typed letters in `LiftedLetters`, below the row
calculus that reads them.
-/
