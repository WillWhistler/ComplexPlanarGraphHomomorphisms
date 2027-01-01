module

public import SymPlGH.Paper.Section14RecordMoveShadedNumbers
public import SymPlGH.Paper.Section14RecordMoveShadedFReadoutDepths
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesAssembly

/-!
# The shaded bigon on records is a move of the run (Lemma 14.9(a) with Lemma 14.23)

At a record of the run where the shaded bigon applies, the record after the move with its forms (`Record.sbF`) keeps
the invariants of the run with sound forms (`SbAt.runInv`) and has the numbers of a move (`sbF_numbers`); the state
after the black bigon (`SBCase.final`) keeps the invariant of the unmarked states, and the value of the instance is
`n^(q-1)` times its value (`SBCase.Valid.final_spec`); the record after the move describes that state
(`SbAt.denotes`), which is clean. So the shaded bigon is a move of the run (`sbF_moveSpec_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The shaded bigon on records is a move of the run** (Lemma 14.9(a) with Lemma 14.23). -/
theorem sbF_moveSpec_of (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) :
    MoveSpec D K Kt letters decs PM .shadedBigon (fun r d => some (r.sbF d ops)) := by
  intro x r d hH hA
  have hH' := hH
  obtain ⟨hrun, hdep, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, -⟩ := hH'
  obtain ⟨nm, Dt, _, _, e, st, ds, c, e₀, h, hval⟩ := sbAt_of_holds D hH hA
  obtain ⟨hrun', hfs', hG⟩ := h.runInv hK hdim PL ops hrot M hbl
  obtain ⟨hq, hc4, hp, hx, hro, hle, hco⟩ :=
    sbF_numbers ops h.den h.uinv h.run hA hcnt4 hcr hcnt hrd (v := vertices D x)
  obtain ⟨k, hv⟩ := h.valid
  obtain ⟨hu', -, hvalF⟩ := hv.final_spec laws h.uinv h.pieces h.spot h.bigon h.black
  have hden' := h.denotes laws hK hdim PL ops hrot M hbl hv
  have hcl' : (k.final Kt).Clean := clean_clean₃ Kt (k.next Kt).strip
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨hrun', Record.sbF_readoutDepths ops hrun hdep d, ?_, by omega, by omega, hkq, hn, hco, by omega, _, k.Dart, inferInstance, inferInstance,
    k.final Kt, hden', hu', hcl', fun p hp' => hG.on p hp', hfs', ?_⟩,
    by simp only [MoveKind.delta]; omega, hc4, by unfold gsize; omega, by unfold gsize; omega, by omega, hco⟩
  · exact le_trans hle hleaves
  · rw [hval]
    unfold uvalue
    rw [hvalF 0 0, hkq, ← hq, pow_succ]
    field_simp

end Move

end SymPlGH.Paper.Section14Record
