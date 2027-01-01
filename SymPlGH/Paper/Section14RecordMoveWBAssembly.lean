module

public import SymPlGH.Paper.Section14RecordReadoutDepthsBase
public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14OpenUnmarkedPlace
public import SymPlGH.Paper.Section14OpenUnmarkedLiftOpen

/-!
# The unshaded bigon on records: the assembly (Theorem 14.10, Lemma 14.23)

The record operation `ubOp` of the unshaded bigon at a dart `d` of the record takes the dart of the bigon on the shore
`L` (`ubDart`: `d` or the next dart `F d` of the bigon), clears, makes the move for the term of the stored form of the
content of the bigon, and brings the trees to normal form.

* `wbAt_of_applies`: the configuration of the unshaded bigon on the dart code of a record is a white bigon of the
  state it describes, at the dart of `L`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The dart of the unshaded bigon on the shore `L`**: `d` itself, or the next dart of the bigon. -/
def ubDart (c : DartCode) (d : ℕ) : ℕ := if c.shore.getD d false = false then d else c.F d

/-- **The unshaded bigon on records**: the clearing, the term and the normal form, at the dart of `L`. -/
def ubOp (clear term : Record → ℕ → Record) (normRec : Record → Record) (r : Record) (d : ℕ) : Option Record :=
  some (normRec (term (clear r (ubDart r.graph d)) (ubDart r.graph d)))

section Translate

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

theorem wb_dartsOf_mem_iff {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l : List ℕ) (x : Dt) :
    x ∈ dartsOf e l ↔ (e x).val ∈ l := by
  simp only [dartsOf, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    split at h
    · next hlt =>
      simp only [Option.some.injEq] at h
      subst h
      simpa using hi
    · simp at h
  · intro h
    exact ⟨(e x).val, h, by simp⟩

/-- The enumeration carries the face walk to `F`. -/
theorem enum_face {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) (z : Dt) :
    (e (facePerm st.S z)).val = r.graph.F (e z) := by
  show (e (st.S.left (st.S.right z))).val = r.graph.L (r.graph.R (e z))
  rw [hL, hR]
  rfl

/-- The face walk on the darts is the walk `F` of the code, at every power. -/
theorem enum_face_pow {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) (k : ℕ) (z : Dt) :
    (e ((facePerm st.S ^ k) z)).val = r.graph.F^[k] (e z) :=
  enum_pow e (facePerm st.S) r.graph.F (enum_face hL hR) k z

/-- Two darts on one face are on one cycle of `F`. -/
theorem sameCycle_code {Dt : Type} [Fintype Dt] [DecidableEq Dt] {r : Record} {e : Dt ≃ Fin r.graph.count}
    {st : OState Dt} (hL : ∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) {a b : Dt}
    (h : (facePerm st.S).SameCycle a b) : r.graph.SameCycle r.graph.F (e a) (e b) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hcard : Fintype.card Dt = r.graph.count := by simpa using Fintype.card_congr e
  set p := Function.minimalPeriod (facePerm st.S) a
  have hp : p ≤ r.graph.count := hcard ▸ Function.minimalPeriod_le_card
  have hper : Function.IsPeriodicPt (facePerm st.S) (orderOf (facePerm st.S)) a := by
    show (⇑(facePerm st.S))^[orderOf (facePerm st.S)] a = a
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hp0 : 0 < p := hper.minimalPeriod_pos (orderOf_pos _)
  have hkm : ((facePerm st.S) ^ (k % p)) a = b := by
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hk]
  unfold DartCode.SameCycle
  rw [List.any_eq_true]
  refine ⟨k % p, List.mem_range.mpr (by have := Nat.mod_lt k hp0; omega), ?_⟩
  rw [← enum_face_pow hL hR, hkm]
  simp

/-- **The configuration of the unshaded bigon on the record is a white bigon of the state** it describes, at the dart
of `L` that `ubDart` names. -/
theorem wbAt_of_applies {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st)
    (hu : UInv Kt letters decs PM st) {d : ℕ} (ha : Applies r .unshadedBigon d) :
    ∃ x, WBAt st x ∧ (e x).val = ubDart r.graph d := by
  obtain ⟨hlt, hFF, hFne, hout, hsh, hsc⟩ := ha
  obtain ⟨-, ⟨hL, hR, hS, hC, -, -, -, outer, inner, hfaces, ⟨ds₀, hp, hom⟩, -⟩, -⟩ := hd
  have hF := enum_face hL hR
  have hinj : ∀ a b : Dt, (e a).val = (e b).val → a = b := fun a b h => e.injective (Fin.ext h)
  let y := e.symm ⟨d, hlt⟩
  have hy : (e y).val = d := by simp [y]
  have hcyc := uinv_outer_cycle hu hp
  have hy₁ : facePerm st.S y ≠ y := fun h => hFne (by rw [← hy, ← hF, h])
  have hy₂ : facePerm st.S (facePerm st.S y) = y := hinj _ _ (by rw [hF, hF, hy, hFF])
  have two : TwoDartCycle (facePerm st.S) y := ⟨hy₁.symm, rfl, hy₂⟩
  have hnot : ∀ z, (e z).val ∉ r.outerDarts → ¬ st.OuterP z := by
    intro z hz ⟨L, hL', hzL⟩
    rw [hp] at hL'
    simp only [facePieces, List.mem_singleton] at hL'
    subst hL'
    obtain ⟨-, j, t, hds, -⟩ := hom
    rw [hds, List.mem_rotate, wb_dartsOf_mem_iff] at hzL
    apply hz
    simp [Record.outerDarts, hfaces, hzL]
  have hnoty : ¬ st.OuterP y := hnot y (by rw [hy]; exact hout)
  have hfaces_ne : ¬ (facePerm st.S).SameCycle (st.S.right y) (st.S.right (facePerm st.S y)) := by
    intro h
    apply hsc
    have := sameCycle_code hL hR h
    rwa [hR, hR, hF, hy] at this
  have hwhite : st.C.faceColour y = false := by
    rw [hC, hy]
    exact hsh
  by_cases hshore : r.graph.shore.getD d false = false
  · refine ⟨y, ⟨⟨two, hnoty, hfaces_ne⟩, hwhite, by rw [hS, hy, hshore]⟩, by rw [ubDart, if_pos hshore, hy]⟩
  · have hshy : st.C.shore y = true := by rw [hS, hy]; simpa using hshore
    refine ⟨facePerm st.S y, ⟨⟨two.next, fun ho => ?_, ?_⟩, by rw [st.C.colourAtFace, hwhite], ?_⟩, ?_⟩
    · obtain ⟨L, hL', hzL⟩ := ho
      apply hnoty
      refine ⟨L, hL', ?_⟩
      rw [hp] at hL'
      simp only [facePieces, List.mem_singleton] at hL'
      subst hL'
      rw [← hy₂]
      exact hcyc.apply_mem hzL
    · rw [hy₂]
      exact fun h => hfaces_ne h.symm
    · rw [st.C.shore_at_next_face, hshy]
      rfl
    · rw [ubDart, if_neg hshore, hF, hy]

end Translate

/-! ## The move -/

section Move

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The unshaded bigon on records** (Theorem 14.10 with Lemma 14.23): from the clearing, the term, the value of one
term and the normal form of the trees, the record operation `ubOp` is a move of the run at an unshaded bigon. -/
theorem ubOp_moveSpec
    (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (clear term : Record → ℕ → Record) (termOf : Record → ℕ → NFTerm) (normRec : Record → Record)
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hclear : WBClearSpec Kt K letters decs PM clean ops₀ clear)
    (hterm : WBTermSpec Kt K letters decs PM vac clean K.bank K.gen K.wire termOf term)
    (hone : WBOneTerm Kt letters decs PM vac clean K.bank K.gen)
    (hnorm : NormRecSpec Kt K letters decs PM normRec)
    (hclean : ∀ {E : Type} [Fintype E] [DecidableEq E] (s : OState E), (clean s).Clean)
    (laws : KitLaws Kt letters decs) (hdimpos : ∀ c ∈ letters, 0 < Kt.dim c)
    (wl : WhiteLaws Kt decs PM K.bank vac K.gen)
    (hrot : ops₀.rotInv = true) (PL : PassLaws Kt letters)
    (hmc : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbase : ∀ N, (K.bank true (K.wire N) ∨ K.bank false (K.wire N)) →
      (K.base N).src = [] ∧ (K.base N).tgt = [K.wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (K.wire N) a)
    (hdep : MoveSpecDepths D K Kt letters decs PM .unshadedBigon (ubOp clear term normRec)) :
    MoveSpec D K Kt letters decs PM .unshadedBigon (ubOp clear term normRec) := by
  intro x r d hH hA
  have hD' := hdep x r d hH hA _ rfl
  obtain ⟨hrun, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨x₀, hwb, hx₀⟩ := wbAt_of_applies hde hu hA
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false x₀
  obtain ⟨c, spot⟩ := exists_spot hu hp
  have hoi := OState.openInv_liftAt hu hp spot
  have hwbL : WBAt (st.liftAt c) x₀ := ⟨hwb.move, hwb.white, hwb.shoreL⟩
  -- the clearing
  obtain ⟨nm₁, e₁, hd₁, he₁, hdisk, hshX, hshY, hvis, hhang, hs₁, hfs₁, hg₁, hq₁, hc₁, hr₁, hv₁, hcross₁, hp₁, hx₁⟩ :=
    hclear st r nm e ds c x₀ laws hdimpos hrot PL hmc
      (fun fm hfm => ⟨fun b hb => (hrun.formsInBanks fm hfm).1 b hb, fun b hb => (hrun.formsInBanks fm hfm).2 b hb⟩)
      hde hu hcl (hrun.stageInv hon) hrun.normal hfs hp spot hoi hwbL
  have he₁x : (e₁ x₀).val = (e x₀).val := he₁ x₀
  have hl₁ : (clear r (e x₀).val).treeLeaves ≤ r.treeLeaves := by
    rw [Record.treeLeaves_eq, Record.treeLeaves_eq, hc₁, hr₁]
  -- the term
  have h4 : 4 ≤ r.graph.count := by
    have := ubCode_count (C := st.C) hwb.move r.graph e hde.2.1.1 hde.2.1.2.1 (d := (e x₀).val) (.inl rfl)
    omega
  obtain ⟨hexp, nm₂, e₂, hd₂, hs₂, hfs₂, hg₂, hq₂, hc₂, hr₂, hv₂, hp₂, hx₂⟩ :=
    hterm hbase st (clear r (e x₀).val) nm₁ e₁ ds c x₀ r.treeLeaves hu hcl hp spot hoi hwbL hd₁ hs₁ hfs₁
      (by rw [he₁x]; exact hdisk) (by rw [he₁x]; exact hshX) (by rw [he₁ (facePerm (st.liftAt c).S x₀)]; exact hshY)
      (by rw [he₁x, he₁ (facePerm (st.liftAt c).S x₀)]; exact hvis)
      (by have := Record.hangCount_le hrun.normal; omega) (by rw [hc₁, hv₁, hg₁]; exact hcr)
      (fun fm hfm => hs₁.formsInBanks fm hfm) (fun fm hfm => hs₁.formsGen fm hfm) hl₁ hcross₁
      (by rw [hr₁]; have := Record.treeLeaves_eq r; omega) (by rw [hq₁]; omega)
  -- the value of the term
  obtain ⟨hu₂, hval₂⟩ := hone laws wl st ds c x₀ _ hu hcl hp spot hwbL hexp
  -- the normal form
  obtain ⟨nm₃, e₃, hd₃, hrun₃, hon₃, hfs₃, hg₃, hq₃, hc₃, hr₃, hv₃, hl₃, hp₃, hx₃⟩ := hnorm _ _ nm₂ e₂ hd₂ hu₂ (hclean _).1 hs₂ hfs₂
  -- the count of the darts
  set j := (e₁ x₀).val with hj
  have hcode := ubCode_count (C := st.C) hwb.move r.graph e hde.2.1.1 hde.2.1.2.1 (d := j) (.inl he₁x.symm)
  have hcode' : (ubCode (clear r (e x₀).val).graph j).count + 4 = r.graph.count := by
    rw [hg₁]; exact hcode
  simp only [ubOp, ← hx₀]
  rw [show term (clear r (e x₀).val) (e x₀).val = term (clear r (e x₀).val) j from congrArg _ he₁x.symm]
  simp only [← hx₀] at hD'
  rw [show term (clear r (e x₀).val) (e x₀).val = term (clear r (e x₀).val) j from congrArg _ he₁x.symm] at hD'
  refine ⟨⟨hrun₃, hD', ?_, ?_, ?_, hkq, hn, ?_, ?_, nm₃, _, inferInstance, inferInstance, _, hd₃.denotes, hu₂, hclean _, hon₃, hfs₃, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Record.treeLeaves_eq (normRec (term (clear r (e x₀).val) j))
    have := Record.treeLeaves_eq r
    omega
  · rw [hg₃, hg₂, wbCode_count]; omega
  · rw [hg₃, hg₂, wbCode_count, hq₃]; omega
  · rw [hg₃, hg₂, wbCode_count, hc₃, hv₃]; omega
  · rw [hg₃, hg₂, wbCode_count, hr₃, hr₂, hr₁]; omega
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hq : (normRec (term (clear r (e x₀).val) j)).q + 1 = r.q := by rw [hq₃]; omega
    rw [hval, hval₂, hkq, ← hq, pow_succ]
    field_simp
    rfl
  · simp only [MoveKind.delta]; rw [hq₃]; omega
  · rw [hg₃, hg₂, wbCode_count]; omega
  · have hlg := Record.treeLeaves_le_gsize hcr hcnt hrd
    have := stage_bounds r.treeLeaves r.graph.count (gsize D x) (by unfold gsize; omega) (by unfold gsize; omega)
      (by unfold gsize; omega)
    have := Record.treeCrossings_le hrun.normal
    rw [hg₁] at hp₂
    omega
  · have hlg := Record.treeLeaves_le_gsize hcr hcnt hrd
    have := stage_bounds r.treeLeaves r.graph.count (gsize D x) (by unfold gsize; omega) (by unfold gsize; omega)
      (by unfold gsize; omega)
    rw [hg₁] at hx₂
    have h₂ : normExprBound (term (clear r (e x₀).val) j).treeLeaves ≤ normExprBound r.treeLeaves := by
      unfold normExprBound
      have := Record.treeLeaves_eq (term (clear r (e x₀).val) j)
      have := Record.treeLeaves_eq r
      omega
    omega
  · omega
  · rw [hg₃, hg₂, wbCode_count, hc₃, hv₃]; omega

end Move

end SymPlGH.Paper.Section14Record
