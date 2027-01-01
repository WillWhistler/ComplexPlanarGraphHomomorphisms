module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SplitKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupEdgeKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ExchKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKeys

/-!
# The strand matrices of the roles as values of their letters at all strand coordinates

See Lemma 17.27. At strand coordinates whose strands sit at the transitions of the configuration, the
strand matrix of a role at a label is the value of its letters at their positions (`copy_atomMatAt`,
`split_atomMatAt`, …). Off such coordinates the condition of the value fails and a nonzero entry of the program is a
nonzero value of the letters (`copyMoves_posVal_ne`, …), so the strand matrix is the value of the letters at every pair
of strand coordinates (`copy_atomMatAt_posVal`, `split_atomMatAt_posVal`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)

/-- **The strand matrix of a copy is the value of its letters** at every pair of strand coordinates. -/
theorem copy_atomMatAt_posVal (hinj : ∀ k, roleOf (ρ.coupon k) = k) {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs)
    (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon .copy))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon .copy)))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon .copy), refs) y x =
      posVal (CopyCond crd (cfgTr tagTr t refs)) (copyPos crd)
        (fun j => frCfg frL t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) l)
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : CopyCond crd (cfgTr tagTr t refs) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)
  · obtain ⟨hg, hy, hx⟩ := hc
    rw [copy_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj t refs l y x _ _ _ _ _ _ _ _ _ _
      _ _ hy hx, ← copyVal_eq_posVal, copyVal]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hg, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hg, hy, hx⟩)]
    simp [frCfg]
  · rw [show posVal (CopyCond crd (cfgTr tagTr t refs)) (copyPos crd)
        (fun j => frCfg frL t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) l)
        (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) = 0 by simp [posVal, hc]]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj .copy t refs l y x] at hne
    unfold roleProgAt at hne
    rw [progMoves_copy] at hne
    have hlen : (toListS (sOf ρ) _ y).length = 4 := by
      rw [length_toListS, copy_output ρ _ rfl]
      simp [strandLen, sOf_even]
    exact hc (posVal_ne_zero_iff.1 (copyMoves_posVal_ne crd par _ _ _
      (fun j => frCfg frL t refs (![Slot.copyR, Slot.copyC, Slot.copyU] j) l) _ _ hne (Or.inl hlen))).1

/-- The position value vanishes off its condition. -/
theorem posVal_of_not {S : Type} {m nk : ℕ} {K : Type} [Field K] {cond : S → S → Prop}
    {pos : Fin m → S → S → Fin nk × Fin nk} {M : Fin m → Matrix (Fin nk) (Fin nk) K} {ys xs : S}
    (h : ¬ cond ys xs) : posVal cond pos M ys xs = 0 := by
  classical
  unfold posVal
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The strand matrix of the role `split` is the value of its letters** at every pair of strand coordinates. -/
theorem split_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.split b)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.split b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.split b)), refs) y x =
      posVal (SplitCond crd (cfgTrX tagTr lineR trXL (.split b) t refs l)) (splitPos crd) (fun j => frCfg frL t refs
          (.split b j) l) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (SplitCond crd (cfgTrX tagTr lineR trXL (.split b) t refs l)) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _
      x)
  · obtain ⟨hy, hx⟩ := hc
    rw [split_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (hinj := hinj) (o := b) (hg := rfl)
        (t := t)
      (refs := refs) (l := l) (hy := hy) (hx := hx), ← splitVal_eq_posVal, splitVal,
      ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hx⟩)]
  · rw [posVal_of_not hc]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.split b) t refs l y x] at hne
    have hlen : (toListS (sOf ρ) _ x).length = 4 := by
      rw [length_toListS, split_input ρ b]
      simp [strandLen, sOf_odd]
    exact hc (posVal_ne_zero_iff.1 (split_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      b t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

/-- **The strand matrix of the role `cup` is the value of its letters** at every pair of strand coordinates. -/
theorem cup_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cup b)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cup b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.cup b)), refs) y x =
      posVal (CupCond crd (cfgTrX tagTr lineR trXL (.cup b) t refs l)) (cupPos crd) (fun j => frCfg frL t refs (.cup b
          j) l) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (CupCond crd (cfgTrX tagTr lineR trXL (.cup b) t refs l)) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)
  · obtain ⟨hy, hx⟩ := hc
    rw [cup_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (hinj := hinj) (o := b) (hg := rfl)
        (t := t)
      (refs := refs) (l := l) (hy := hy) (hx := hx), ← cupVal_eq_posVal, cupVal,
      ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hx⟩)]
  · rw [posVal_of_not hc]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.cup b) t refs l y x] at hne
    have hlen : (toListS (sOf ρ) _ x).length = 2 := by
      rw [length_toListS, cup_input ρ b]
      simp [strandLen, sOf_even]
    exact hc (posVal_ne_zero_iff.1 (cup_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      b t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

/-- **The strand matrix of the role `cap` is the value of its letters** at every pair of strand coordinates. -/
theorem cap_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.cap b)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.cap b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.cap b)), refs) y x =
      posVal (CapCond crd (cfgTrX tagTr lineR trXL (.cap b) t refs l)) (capPos crd) (fun j => frCfg frL t refs (.cap b
          j) l) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (CapCond crd (cfgTrX tagTr lineR trXL (.cap b) t refs l)) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)
  · obtain ⟨hy, hx⟩ := hc
    rw [cap_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (hinj := hinj) (o := b) (hg := rfl)
        (t := t)
      (refs := refs) (l := l) (hy := hy) (hx := hx), ← capVal_eq_posVal, capVal,
      ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hx⟩)]
  · rw [posVal_of_not hc]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.cap b) t refs l y x] at hne
    have hlen : (toListS (sOf ρ) _ x).length = 8 := by
      rw [length_toListS, cap_input ρ b]
      simp [strandLen, sOf_odd]
    exact hc (posVal_ne_zero_iff.1 (cap_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      b t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

/-- **The strand matrix of the role `evenField` is the value of its letters** at every pair of strand coordinates. -/
theorem evenField_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.evenField r)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.evenField r))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.evenField r)), refs) y x =
      posVal (EvenFieldCond crd (cfgTr tagTr t refs) 1) (evenFieldPos crd) (fun j => frCfg frL t refs (.even r j) l)
          (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (EvenFieldCond crd (cfgTr tagTr t refs) 1) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x)
  · obtain ⟨hy, hx⟩ := hc
    rw [evenField_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (hinj := hinj) (r := r) (t := t)
      (refs := refs) (l := l) (hy := hy) (hx := hx), ← evenFieldVal_eq_posVal, evenFieldVal,
      ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hx⟩)]
  · rw [posVal_of_not hc]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.evenField r) t refs l y
      x] at hne
    have hlen : (toListS (sOf ρ) _ x).length = 4 := by
      rw [length_toListS, evenField_input ρ r]
      simp [strandLen, sOf_line, sOf_even]
    exact hc (posVal_ne_zero_iff.1 (evenField_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      r t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

/-- **The strand matrix of the role `oddField` is the value of its letters** at every pair of strand coordinates. -/
theorem oddField_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (b : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddField r b)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddField r b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.oddField r b)), refs) y x =
      posVal (OddFieldCond crd (cfgTrX tagTr lineR trXL (.oddF r b) t refs l) 1) (oddFieldPos crd) (fun j => frCfg frL
          t refs (.oddF r b j) l) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (OddFieldCond crd (cfgTrX tagTr lineR trXL (.oddF r b) t refs l) 1) (toListS (sOf ρ) _ y) (toListS
      (sOf ρ) _ x)
  · obtain ⟨hy, hx⟩ := hc
    rw [oddField_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (hinj := hinj) (r := r) (o := b)
        (hg := rfl) (t := t)
      (refs := refs) (l := l) (hy := hy) (hx := hx), ← oddFieldVal_eq_posVal, oddFieldVal,
      ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hx⟩)]
  · rw [posVal_of_not hc]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.oddField r b) t refs l y x]
        at hne
    have hlen : (toListS (sOf ρ) _ x).length = 4 := by
      rw [length_toListS, oddField_input ρ r b]
      simp [strandLen, sOf_line, sOf_even]
    exact hc (posVal_ne_zero_iff.1 (oddField_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      r b t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

/-- **The strand matrix of the role `oddLeaf` is the value of its letters** at every pair of strand coordinates. -/
theorem oddLeaf_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (r : Fin N) (b : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.oddLeaf r b)), refs) y x =
      posVal (OddLeafCond crd (cfgTrX tagTr lineR trXL (.leaf r b) t refs l) 1) (oddLeafPos crd) (fun j => frCfg frL t
          refs (.leaf r b j) l) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (OddLeafCond crd (cfgTrX tagTr lineR trXL (.leaf r b) t refs l) 1) (toListS (sOf ρ) _ y) (toListS (sOf
      ρ) _ x)
  · obtain ⟨hy, hx⟩ := hc
    rw [oddLeaf_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (hinj := hinj) (r := r) (o := b)
        (hg := rfl) (t := t)
      (refs := refs) (l := l) (hy := hy) (hx := hx), ← oddLeafVal_eq_posVal, oddLeafVal,
      ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hx⟩)]
  · rw [posVal_of_not hc]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.oddLeaf r b) t refs l y
      x] at hne
    have hlen : (toListS (sOf ρ) _ x).length = 6 := by
      rw [length_toListS, oddLeaf_input ρ r b]
      simp [strandLen, sOf_line, sOf_odd]
    exact hc (posVal_ne_zero_iff.1 (oddLeaf_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      r b t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

/-- **The strand matrix of an edge is the sign of its crossings times the value of its letters** at every pair of strand
coordinates. -/
theorem edge_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (b : Bool) {kt : ℕ}
    (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.edge b)), refs) y x =
      edgeSign par (toListS (sOf ρ) _ x) *
        posVal (EdgeCond crd (cfgTrX tagTr lineR trXL (.edge b) t refs l)) (edgePos crd)
          (fun j => frCfg frL t refs (.edge b j) l) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (EdgeCond crd (cfgTrX tagTr lineR trXL (.edge b) t refs l)) (toListS (sOf ρ) _ y)
      (toListS (sOf ρ) _ x)
  · obtain ⟨hy, hx⟩ := hc
    rw [edge_atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (hinj := hinj) (o := b)
        (hg := rfl) (t := t) (refs := refs) (l := l) (hy := hy) (hx := hx), ← edgeVal_eq_posVal, edgeVal,
      ite_eq_left_of_eq_true _ _ (eq_true (by simp)), ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, hx⟩)]
    congr 1
    have e : ∀ j : ℕ, j < 4 → (toListS (sOf ρ) _ x).getD j 0 =
        crd ((cfgTrX tagTr lineR trXL (.edge b) t refs l).1, crdAt crd (toListS (sOf ρ) _ x) j) := by
      intro j hj
      nth_rewrite 1 [hx]
      interval_cases j <;> rfl
    simp only [edgeSign, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]
  · rw [posVal_of_not hc, mul_zero]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.edge b) t refs l y
      x] at hne
    have hlen : (toListS (sOf ρ) _ x).length = 4 := by
      rw [length_toListS, edge_input ρ b]
      simp [strandLen, sOf_odd]
    exact hc (posVal_ne_zero_iff.1 (edge_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      b t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

/-- **The strand matrix of a line exchange is the sign of its crossings times the value of its letters** at every pair
of strand coordinates. -/
theorem exch_atomMatAt_posVal (κ : Lp.K →+* ℂ) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (ℓ : LineLetter N) (b : Bool)
    {kt : ℕ} (t : Fin kt → Fin d) (refs : TagRefs) (l : J₀)
    (y : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
    (x : WordIdx (strandDim (d := sd) (sOf ρ))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))) :
    atomMatAt ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t l
        (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)), refs) y x =
      exchSg par (toListS (sOf ρ) _ x) *
        posVal (ExchCond crd (cfgTrX tagTr lineR trXL (.exch ℓ b) t refs l) 1) (exchPos crd)
          (fun j => frCfg frL t refs (.exch ℓ b j) l) (toListS (sOf ρ) _ y) (toListS (sOf ρ) _ x) := by
  classical
  by_cases hc : (ExchCond crd (cfgTrX tagTr lineR trXL (.exch ℓ b) t refs l) 1) (toListS (sOf ρ) _ y)
      (toListS (sOf ρ) _ x)
  · obtain ⟨hy, hx⟩ := hc
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.exch ℓ b) t refs l]
    generalize toListS (sOf ρ) _ y = ys at hy ⊢
    generalize toListS (sOf ρ) _ x = xs at hx ⊢
    generalize crdAt crd ys 0 = j0 at hy
    generalize crdAt crd ys 1 = j1 at hy
    generalize crdAt crd ys 2 = j2 at hy
    generalize crdAt crd ys 3 = j3 at hy
    generalize crdAt crd ys 4 = j4 at hy
    generalize crdAt crd ys 5 = j5 at hy
    generalize crdAt crd xs 0 = i0 at hx
    generalize crdAt crd xs 1 = i1 at hx
    generalize crdAt crd xs 2 = i2 at hx
    generalize crdAt crd xs 3 = i3 at hx
    generalize crdAt crd xs 4 = i4 at hx
    generalize crdAt crd xs 5 = i5 at hx
    subst hy hx
    unfold roleProgAt
    rw [progMoves_exch]
    simp only [exchT, exchCrosses, List.cons_append, List.nil_append, List.map_cons, List.map_nil, TMove.toMove]
    rw [kern_exch_apply, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, cfgL_crd, ite_mul_six]
    unfold posVal ExchCond
    simp only [crdAt, List.getD_cons_succ, List.getD_cons_zero, crdIdx_crd]
    refine congrArg _ (if_congr ?_ ?_ rfl)
    · simp only [and_true]
    · simp [Fin.prod_univ_six, exchPos, crdAt, crdIdx_crd]
  · rw [posVal_of_not hc, mul_zero]
    by_contra hne
    rw [atomMatAt_role ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj (.exch ℓ b) t refs l y
      x] at hne
    have hlen : (toListS (sOf ρ) _ x).length = 6 := by
      rw [length_toListS, exch_input ρ ℓ b]
      simp [strandLen, sOf_odd, sOf_ofLine]
    exact hc (posVal_ne_zero_iff.1 (exch_posVal_of_kern (κ := κ) ρ tagTr lineR trXL crd frL frRL frSh plainML par
      ℓ b t refs l _ _ ((map_ne_zero κ).2 hne) (Or.inr hlen))).1

omit [Fintype G] [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] in
/-- **A graded letter at one transition** at any pair of strand coordinates: the entry of its matrix when both sit at
the transition, zero otherwise. -/
theorem gradedL_moveL_any (g : G) (M : Matrix (Fin n) (Fin n) Lp.K) (a b : Fin sd) :
    gradedL crd (moveL g g M) a b =
      if a = crd (g, crdIdx crd a) ∧ b = crd (g, crdIdx crd b) then M (crdIdx crd a) (crdIdx crd b) else 0 := by
  classical
  by_cases hab : (∃ p, crd p = a) ∧ ∃ p, crd p = b
  · obtain ⟨⟨⟨g', i'⟩, rfl⟩, ⟨⟨g₀, i⟩, rfl⟩⟩ := hab
    rw [gradedL_crd, crdIdx_crd, crdIdx_crd]
    simp only [moveL, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true]
    split_ifs <;> rfl
  · have hl : gradedL crd (moveL g g M) a b = 0 := by
      by_contra hne
      obtain ⟨g', i', g₀, i, rfl, rfl, -⟩ := gradedL_ne_zero crd hne
      exact hab ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    rw [hl, ite_eq_right_of_eq_false _ _ (eq_false fun h => hab ⟨⟨_, h.1.symm⟩, ⟨_, h.2.symm⟩⟩)]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
