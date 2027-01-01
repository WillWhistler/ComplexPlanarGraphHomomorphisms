module

public import SymPlGH.Paper.Section14CompositeSourcesMoveLeafOp
public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The sources at the unshaded bigon (Theorem 14.10 on records; Section 14.10, Lemma 14.43)

The unshaded bigon (`ubOp`) is its clearing, the term of its stored form in its three stages (the vacuum step, the
host visit and the merge), and the normal form of the trees. When each stage grows the record (`Record.SGrow`), the
move checks the sources (`ubOp_moveSpecSrc`). The normal form of the trees keeps the expressions and the forms and
extends the program (`sGrow_normRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The normal form of the trees grows the record.** -/
theorem sGrow_normRec (r : Record) : Record.SGrow K r (normRec r) := by
  obtain ⟨more, hm⟩ := normList_grow_rs r.trees (r.program, r.normKey)
  exact sGrow_of_same ⟨more, hm⟩ rfl rfl

/-- **The end of a move written by steps that grow the record.** -/
theorem finish_sGrow {r r₀ rE r' : Record} (h0 : r.Extends r₀) (hex : r₀.exprs = r.exprs) (hfo : r₀.forms = r.forms)
    (hG : Record.SGrow K r₀ rE) (he : r'.exprs = rE.exprs) (hp : r'.program = rE.program)
    (hF : ∀ Rf, r.Extends Rf → FW K Rf r) (hrs' : r'.RotSides) :
    r.Extends r' ∧ ∀ Rf, r'.Extends Rf → ∀ j, r.exprs.length ≤ j → j < r'.exprs.length →
      (∀ i, i < j → Record.SrcOK K Rf i) → ∀ e, Rf.exprs[j]? = some e → ENode.Critical e →
        Record.SrcOK K Rf j := by
  have hE : rE.Extends r' := ⟨⟨[], by simp [hp]⟩, ⟨[], by simp [he]⟩⟩
  have hext : r.Extends r' := extends_trans (extends_trans h0 hG.ext) hE
  refine ⟨hext, fun Rf hR j hj1 hj2 _ e hej hce => ?_⟩
  have hR' : rE.Extends Rf := extends_trans hE hR
  have hrot : ∀ i, i < rE.exprs.length → RotAt Rf i := by
    intro i hi; rw [← he] at hi; exact rotAt_of_rotSides hrs' hR i hi
  have hF₀ : FW K Rf r₀ := fun fm hfm => hF Rf (extends_trans hext hR) fm (by rw [← hfo]; exact hfm)
  exact (hG.step Rf hR' hrot hF₀).2 j (by rw [hex]; exact hj1) (by rw [← he]; exact hj2) e hej hce

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)

/-- **The unshaded bigon checks the sources** (Theorem 14.10 on records) when its clearing and its term grow the
record. -/
theorem ubOp_moveSpecSrc (hK : K.DetachedLocal) (hbase : ∀ b, (K.base b).tgt = [K.wire b])
    {clear term : Record → ℕ → Record} (hclear : ∀ r i, Record.SGrow K r (clear r i))
    (hterm : ∀ r i, Record.SGrow K r (term r i)) :
    MoveSpecSrc D K Kt letters decs PM .unshadedBigon (ubOp clear term normRec) := by
  intro x r r' d hH _ _ _ hop hrs'
  simp only [ubOp, Option.some.injEq] at hop
  subst hop
  have hG := (hclear r (ubDart r.graph d)).trans ((hterm _ (ubDart r.graph d)).trans (sGrow_normRec _))
  exact finish_sGrow (extends_refl r) rfl rfl hG rfl rfl (fun Rf h => fw_of_holds (r := r) D decs PM hK hbase hH h)
    hrs'

end Move

end SymPlGH.Paper.Section14Composite
