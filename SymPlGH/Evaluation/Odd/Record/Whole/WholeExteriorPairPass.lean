module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPairs
public import SymPlGH.Evaluation.Odd.Record.PhysWholeVacua

/-!
# The actions of a vacuum on a pair word through its half-passage and a contraction

Lemma 15.17 (the action composed with the inverse passage is a right action).

A vacuum `v` acts on a pair word `[x, y]` from the left by passing its host past `x` and contracting the word
`[x] ++ host ++ [y]` back to `[x, y]` (`RecordVacua.passLeft`), and from the right by passing its host back past `y`
by the adjoint passage and contracting the same word (`RecordVacua.passRight`). These are bimodule maps and realized
physically with their adjoints when the contraction and the passage are (`obimod_passLeft`, `OPhys.passLeft` and their
right forms).

On a host of four copies of the pair `[d, dᵛ]` and the pair `[dᵛ, d]`, the contraction (`RecordDatum.pairContract`)
closes the outer letters of the word against the ends of the host, joins the two halves of the host by the caps in the
middle, and keeps the second letter of the host and the second-to-last one: all caps are those of `d` and `dᵛ`, so
the contraction is a bimodule map, realized physically with its adjoint when the caps are (`obimod_pairContract`,
`OPhys.pairContract`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws)

/-- **The left action of a vacuum on a pair word** (Lemma 15.17): the host passes the first letter, then the word
`[x] ++ host ++ [y]` is contracted to the pair by `K`. -/
def passLeft (v : X.V) (x y : Fin R.letters) (K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]) :
    R.OMap (X.host v ++ [x, y]) [x, y] :=
  ocomp laws K (ocast R (List.append_assoc _ _ _) rfl (otensor laws (X.pass v x) (oid laws [y])))

/-- **The right action of a vacuum on a pair word** (Lemma 15.17): the host passes back over the second
letter by the adjoint passage, then the word `[x] ++ host ++ [y]` is contracted to the pair by `K`. -/
def passRight (v : X.V) (x y : Fin R.letters) (K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]) :
    R.OMap ([x, y] ++ X.host v) [x, y] :=
  ocomp laws K (ocast R (show [x] ++ ([y] ++ X.host v) = [x, y] ++ X.host v from rfl)
    (List.append_assoc [x] (X.host v) [y]).symm
    (otensor laws (oid laws [x]) (oadj laws (X.pass v y))))

variable {X}

/-- The left passage of a bimodule map is a bimodule map. -/
theorem obimod_passLeft (v : X.V) (x y : Fin R.letters) {K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]}
    (hK : R.OBimod laws K) : R.OBimod laws (X.passLeft v x y K) :=
  obimod_ocomp hK (obimod_ocast _ _ (obimod_otensor (X.obimod_pass v x) (obimod_oid laws _)))

/-- The right passage of a bimodule map is a bimodule map. -/
theorem obimod_passRight (v : X.V) (x y : Fin R.letters) {K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]}
    (hK : R.OBimod laws K) : R.OBimod laws (X.passRight v x y K) :=
  obimod_ocomp hK (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_oadj laws (X.obimod_pass v y))))

end RecordVacua

variable (laws) in
/-- **The contraction of a host of four pairs `[d, dᵛ]` against the pair `[dᵛ, d]`** (Lemma 15.17): on
`[dᵛ, d, dᵛ, d, dᵛ, d, dᵛ, d, dᵛ, d]`, the caps of `d` on the first two, the middle two and the last two letters, then
the cap of `dᵛ` on the two letters joining the halves; the second letter of the host and the second-to-last one
remain. -/
def pairContract (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) :
    R.OMap [R.dual d, d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d, d] [R.dual d, d] :=
  ocomp laws (ocast R (by rw [hdd]; rfl) rfl
      (otensor laws (oid laws [R.dual d]) (otensor laws (ocap laws (R.dual d)) (oid laws [d]))))
    (otensor laws (ocap laws d) (otensor laws (oid laws [R.dual d, d])
      (otensor laws (ocap laws d) (otensor laws (oid laws [R.dual d, d]) (ocap laws d)))))

namespace RecordVacua

variable {X : RecordVacua laws}

end RecordVacua

end RecordDatum

/-! ### Realized physically -/

namespace OPhys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {PF : PhysicalFrame R q}
  {CL : RecordCodeLegs R laws q} (C : PhysicalClosure PF laws CL)
include C

omit C in
/-- The adjoint of a map realized physically with its adjoint is realized physically with its adjoint. -/
theorem oadj {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : OPhys laws PF f) :
    OPhys laws PF (RecordDatum.oadj laws f) := by
  refine ⟨RecordDatum.obimod_oadj laws hf.1, hf.2.2, ?_⟩
  rw [RecordDatum.oadj_oadj laws f hf.1.1]
  exact hf.2.1

/-- **The left action of a vacuum on a pair word is realized physically with its adjoint** when its passage and the
contraction are. -/
theorem passLeft {X : RecordDatum.RecordVacua laws} (v : X.V) (x y : Fin R.letters)
    {K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]} (hK : OPhys laws PF K) (hP : OPhys laws PF (X.pass v x)) :
    OPhys laws PF (X.passLeft v x y K) :=
  OPhys.ocomp C hK (OPhys.ocast _ _ (OPhys.otensor C hP (OPhys.oid C _)))

/-- **The right action of a vacuum on a pair word is realized physically with its adjoint** when its passage and the
contraction are. -/
theorem passRight {X : RecordDatum.RecordVacua laws} (v : X.V) (x y : Fin R.letters)
    {K : R.OMap ([x] ++ X.host v ++ [y]) [x, y]} (hK : OPhys laws PF K) (hP : OPhys laws PF (X.pass v y)) :
    OPhys laws PF (X.passRight v x y K) :=
  OPhys.ocomp C hK (OPhys.ocast _ _ (OPhys.otensor C (OPhys.oid C _) (OPhys.oadj hP)))

/-- **The contraction of a host of four pairs against a pair is realized physically with its adjoint** when the caps
of `d` and `dᵛ` are. -/
theorem pairContract (d : Fin R.letters) (hdd : R.dual (R.dual d) = d)
    (hd : OPhys laws PF (RecordDatum.ocap laws d)) (hd' : OPhys laws PF (RecordDatum.ocap laws (R.dual d))) :
    OPhys laws PF (RecordDatum.pairContract laws d hdd) :=
  OPhys.ocomp C (OPhys.ocast _ _ (OPhys.otensor C (OPhys.oid C _) (OPhys.otensor C hd' (OPhys.oid C _))))
    (OPhys.otensor C hd (OPhys.otensor C (OPhys.oid C _) (OPhys.otensor C hd
      (OPhys.otensor C (OPhys.oid C _) hd))))

end OPhys

end SymPlGH.Evaluation.Odd.Record
