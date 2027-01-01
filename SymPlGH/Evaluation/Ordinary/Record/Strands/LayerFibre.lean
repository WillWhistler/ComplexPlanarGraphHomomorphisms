module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKron

/-!
# The fibre value of a layer of one-letter atoms

See Lemmas 17.27 and 17.16.

The embedding of the fibre of a word at outer labels into the coordinates of the labelled evaluation is an isometry
(`fibreEmb_gram`), and the labelled evaluation of the fibre blocks of an expression composed with it is the
embedding composed with the fibre value (`lvalB_mul_fibreEmbΨ`). An operator by position block-diagonal in the labels,
lifted to the labelled evaluation, acts on the embedding as its compression by the Kronecker embedding
(`liftPos_mul_fibreEmb`).

A layer of a word (`cfgLayer`) has a one-letter atom at the positions of a set of ports and the identity elsewhere.
When the block of each port atom is a family of label blocks on its one-letter word, the labelled evaluation of the
layer is the lift of the operator by position of the Kronecker operators of these families (`lvalB_cfgLayer`), and the
fibre value of the layer is the compression of that operator by the Kronecker embedding (`fval_cfgLayer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)

/-! ## The embedding of the fibre of a word -/

open Classical in
/-- **The embedding of the fibre of a word at outer labels is an isometry.** -/
theorem fibreEmb_gram (w : List (Fin n)) (a c : J₀) : (fibreEmb Φ σ w a c)ᴴ * fibreEmb Φ σ w a c = 1 := by
  ext y y'
  rw [← kronAt_gram Φ σ w a c]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ p : Path J₀ w, star (fibreEmb Φ σ w a c (p, s) y) * fibreEmb Φ σ w a c (p, s) y' =
      if p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s then
        star (kronAt Φ σ w a c s y) * kronAt Φ σ w a c s y' else 0 := by
    intro p
    simp only [fibreEmb]
    split_ifs <;> simp
  simp only [h]
  refine sum_fit_mul Φ σ w a c s _ fun hz => ?_
  exact exists_fit_of_kronAt_ne Φ σ w a c s y fun h0 => hz (by rw [h0, star_zero, zero_mul])

section Expr

variable {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **The labelled evaluation of the fibre blocks on the embedding of the fibre**, as matrices. -/
theorem lvalB_mul_fibreEmbΨ {u v : List (Fin n)} (e : PExpr A inp out u v) (a c : J₀) :
    lvalB (fibreBlkΨ Φ σ Ψ) e * fibreEmb Φ σ u a c = fibreEmb Φ σ v a c * fval Φ σ Ψ e a c := by
  refine ext_of_mulVec_single fun j => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, lvalB_mulVec_fibreEmbΨ]

end Expr

open Classical in
/-- **An operator by position block-diagonal in the labels acts on the embedding of the fibre** as its compression by
the Kronecker embedding. -/
theorem liftPos_mul_fibreEmb (w : List (Fin n)) (G : PosFam (pdim Φ σ)) (hG : LabelDiag Φ σ G) (a c : J₀) :
    liftPos J₀ w G * fibreEmb Φ σ w a c =
      fibreEmb Φ σ w a c * ((kronAt Φ σ w a c)ᴴ * posOp w G * kronAt Φ σ w a c) := by
  ext ⟨p, s⟩ y
  rw [liftPos_mul_apply]
  have hK : kronAt Φ σ w a c * ((kronAt Φ σ w a c)ᴴ * posOp w G * kronAt Φ σ w a c) = posOp w G * kronAt Φ σ w a c := by
    rw [← kronAt_posOp Φ σ w G hG a c]
    simp only [Matrix.mul_assoc]
  have hR : (fibreEmb Φ σ w a c * ((kronAt Φ σ w a c)ᴴ * posOp w G * kronAt Φ σ w a c)) (p, s) y =
      if p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s then (posOp w G * kronAt Φ σ w a c) s y else 0 := by
    rw [← hK, Matrix.mul_apply, Matrix.mul_apply]
    simp only [fibreEmb]
    split_ifs <;> simp
  rw [hR, Matrix.mul_apply]
  split_ifs with hc
  · refine Finset.sum_congr rfl fun s' _ => ?_
    by_cases h0 : posOp w G s s' = 0
    · rw [h0, zero_mul, zero_mul]
    · have hfit := (posOp_fit Φ σ w G hG s s' h0 p).1 hc.2.2
      simp only [fibreEmb, hc.1, hc.2.1, hfit, and_self, ↓reduceIte]
  · refine Finset.sum_eq_zero fun s' _ => ?_
    by_cases h0 : posOp w G s s' = 0
    · rw [h0, zero_mul]
    · have hn : ¬ (p 0 = a ∧ p (Fin.last _) = c ∧ LabelsFit Φ σ w p s') := fun h' =>
        hc ⟨h'.1, h'.2.1, (posOp_fit Φ σ w G hG s s' h0 p).2 h'.2.2⟩
      simp only [fibreEmb, hn, ↓reduceIte, mul_zero]

/-! ## Layers of one-letter atoms -/

/-- **The atoms of a configured coupon**: the port atoms `(position, letter)` on one-letter words, and the coupon. -/
abbrev CfgAtom (n : ℕ) : Type := (ℕ × Fin n) ⊕ Unit

/-- The input words of the atoms of a configured coupon with input word `u`. -/
@[reducible] def cfgInp {n : ℕ} (u : List (Fin n)) : CfgAtom n → List (Fin n)
  | .inl a => [a.2]
  | .inr _ => u

/-- The output words of the atoms of a configured coupon with output word `v`. -/
@[reducible] def cfgOut {n : ℕ} (v : List (Fin n)) : CfgAtom n → List (Fin n)
  | .inl a => [a.2]
  | .inr _ => v

/-- **A layer of a word**: the port atom at the positions of the ports from the position `m` on, the identity
elsewhere. -/
def cfgLayer (u v : List (Fin n)) (port : ℕ → Bool) :
    ∀ w : List (Fin n), ℕ → PExpr (CfgAtom n) (cfgInp u) (cfgOut v) w w
  | [], _ => .id []
  | x :: w, m => .tensor (cond (port m) (PExpr.atom (Sum.inl (m, x)) : PExpr (CfgAtom n) (cfgInp u) (cfgOut v) [x] [x])
      (.id [x])) (cfgLayer u v port w (m + 1))

/-- **The operator by position of the ports**: the Kronecker operators of the families of the ports at their
positions from `m` on, the identity elsewhere. -/
def cfgFam (port : ℕ → Bool)
    (Q : ℕ → ∀ y : Fin n, ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ) (m : ℕ) :
    PosFam (pdim Φ σ) :=
  fun i y => if port (m + i) then readerKron Φ σ y (Q (m + i) y) else 1

/-- The configured families are label-diagonal. -/
theorem labelDiag_cfgFam (port : ℕ → Bool)
    (Q : ℕ → ∀ y : Fin n, ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ) (m : ℕ) :
    LabelDiag Φ σ (cfgFam Φ σ port Q m) := by
  intro k y s s' h
  simp only [cfgFam] at h
  split_ifs at h with hp
  · exact readerKron_labels Φ σ y _ s s' h
  · by_contra hne
    exact h (Matrix.one_apply_ne fun e => hne (e ▸ rfl))

/-- Shifting the configured family at `m` by one gives the configured family at `m + 1`. -/
theorem cfgFam_shift (port : ℕ → Bool)
    (Q : ℕ → ∀ y : Fin n, ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ) (m : ℕ) :
    PosFam.shift 1 (cfgFam Φ σ port Q m) = cfgFam Φ σ port Q (m + 1) := by
  funext i y
  show (if port (m + (i + 1)) then readerKron Φ σ y (Q (m + (i + 1)) y) else 1) =
    if port (m + 1 + i) then readerKron Φ σ y (Q (m + 1 + i) y) else 1
  rw [show m + (i + 1) = m + 1 + i by omega]

variable {u v : List (Fin n)} (port : ℕ → Bool)
  (Q : ℕ → ∀ y : Fin n, ∀ a c : J₀, Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ)
  (Ψ Ψ₁ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (cfgOut v k)) a c) (Φ.Idx (ofList σ (cfgInp u k)) a c) ℂ)

include Ψ Ψ₁ in
/-- **The labelled evaluation of a layer** is the lift of the operator by position of its ports, composed with the
labelled evaluation of the layer whose port atoms carry the identity. -/
theorem lvalB_cfgLayer (hΨ : ∀ k y, Ψ (.inl (k, y)) = Q k y) (hΨ₁ : ∀ k y, Ψ₁ (.inl (k, y)) =
      fun a c => (1 : Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ)) :
    ∀ (w : List (Fin n)) (m : ℕ), lvalB (fibreBlkΨ Φ σ Ψ) (cfgLayer u v port w m) =
      liftPos J₀ w (cfgFam Φ σ port Q m) * lvalB (fibreBlkΨ Φ σ Ψ₁) (cfgLayer u v port w m)
  | [], m => by
    show (1 : Matrix _ _ ℂ) = liftPos J₀ [] (cfgFam Φ σ port Q m) * 1
    rw [liftPos_eq_one [] (fun k hk => absurd hk (Nat.not_lt_zero k)), Matrix.one_mul]
  | x :: w, m => by
    have ih := lvalB_cfgLayer hΨ hΨ₁ w (m + 1)
    have hpiece : lvalB (fibreBlkΨ Φ σ Ψ)
        (cond (port m) (PExpr.atom (Sum.inl (m, x)) : PExpr (CfgAtom n) (cfgInp u) (cfgOut v) [x] [x]) (.id [x])) =
        liftPos J₀ [x] (cfgFam Φ σ port Q m) * lvalB (fibreBlkΨ Φ σ Ψ₁)
          (cond (port m) (PExpr.atom (Sum.inl (m, x)) : PExpr (CfgAtom n) (cfgInp u) (cfgOut v) [x] [x])
            (.id [x])) := by
      cases hp : port m with
      | false =>
        show (1 : Matrix _ _ ℂ) = liftPos J₀ [x] (cfgFam Φ σ port Q m) * 1
        rw [liftPos_eq_one [x] fun k hk => by
          obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
          funext y
          simp [cfgFam, hp], Matrix.one_mul]
      | true =>
        have hdiag : LabelDiag Φ σ (PosFam.single 0 fun y => readerKron Φ σ y (Q m y)) :=
          labelDiag_single_readerKron Φ σ 0 (Q m)
        have hpos : posOp [x] (PosFam.single 0 fun y => readerKron Φ σ y (Q m y)) = kronTot Φ σ [x] (Q m x) := by
          rw [← readerKron_kronecker]
          show PosFam.single 0 (fun y => readerKron Φ σ y (Q m y)) 0 x ⊗ₖ
            posOp [] (PosFam.shift 1 (PosFam.single 0 fun y => readerKron Φ σ y (Q m y))) = _
          simp only [PosFam.single, ↓reduceIte]
          rfl
        have hproj : projFamily Φ σ (A := CfgAtom n) (inp := cfgInp u) (out := cfgOut v)
            (fun _ => PosFam.single 0 fun y => readerKron Φ σ y (Q m y)) (fun _ => 1) Ψ₁ (.inl (m, x)) =
            Ψ (.inl (m, x)) := by
          funext a c
          rw [hΨ m x]
          simp only [projFamily, posOp_one, Matrix.mul_one]
          show (kronAt Φ σ [x] a c)ᴴ * posOp [x] _ * kronAt Φ σ [x] a c * Ψ₁ (.inl (m, x)) a c *
            (kronAt Φ σ [x] a c)ᴴ * kronAt Φ σ [x] a c = Q m x a c
          rw [hΨ₁ m x, hpos, kronAt_conj_kronTot Φ σ (List.cons_ne_nil x []) (Q m x) a c, Matrix.mul_one,
            Matrix.mul_assoc, kronAt_gram, Matrix.mul_one]
        have hblk : ∀ (p : Path J₀ [x]) (q : Path J₀ [x]), q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
            fibreBlkΨ Φ σ Ψ (.inl (m, x)) p q =
              posOp [x] (PosFam.single 0 fun y => readerKron Φ σ y (Q m y)) * fibreBlkΨ Φ σ Ψ₁ (.inl (m, x)) p q *
                posOp [x] 1 := by
          intro p q _ _
          rw [← fibreBlkΨ_projFamily Φ σ (A := CfgAtom n) (inp := cfgInp u) (out := cfgOut v)
            (fun _ => PosFam.single 0 fun y => readerKron Φ σ y (Q m y)) (fun _ => 1) Ψ₁ (.inl (m, x)) hdiag
            (labelDiag_one Φ σ) p q]
          exact congrFun (congrFun (fibreBlkΨ_atom_congr Φ σ Ψ _ (.inl (m, x)) hproj).symm p) q
        show lvalB (fibreBlkΨ Φ σ Ψ) (PExpr.atom (inp := cfgInp u) (out := cfgOut v) (.inl (m, x))) =
          liftPos J₀ [x] (cfgFam Φ σ port Q m) *
            lvalB (fibreBlkΨ Φ σ Ψ₁) (PExpr.atom (inp := cfgInp u) (out := cfgOut v) (.inl (m, x)))
        rw [lvalB_atom_posOp (fibreBlkΨ Φ σ Ψ₁) (fibreBlkΨ Φ σ Ψ) (.inl (m, x)) _ 1 hblk, liftPos_one,
          Matrix.mul_one]
        congr 1
        refine liftPos_congr [x] fun k hk => ?_
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
        funext y
        simp [cfgFam, PosFam.single, hp]
    show tens2 (lvalB (fibreBlkΨ Φ σ Ψ) _) (lvalB (fibreBlkΨ Φ σ Ψ) (cfgLayer u v port w (m + 1))) =
      liftPos J₀ ([x] ++ w) (cfgFam Φ σ port Q m) * tens2 (lvalB (fibreBlkΨ Φ σ Ψ₁) _)
        (lvalB (fibreBlkΨ Φ σ Ψ₁) (cfgLayer u v port w (m + 1)))
    rw [liftPos_mul_tens2, hpiece, ih]
    simp only [List.length_singleton, cfgFam_shift]

/-- The joining of the words of two lists is unitary on the fibres. -/
theorem map_appInv_mul_conjTranspose (u' u'' : List (Fin n)) (a c : J₀) :
    Φ.map (appInv (F := F) σ u' u'') a c * (Φ.map (appInv (F := F) σ u' u'') a c)ᴴ = 1 := by
  have h1 : (appInv (F := F) σ u' u'').1 * (appInv (F := F) σ u' u'').1ᴴ = 1 := by
    show SymPlGH.OrderedCoordinateMatrix.ofEquiv (appendEquiv' F σ u' u'').symm *
      (SymPlGH.OrderedCoordinateMatrix.ofEquiv (appendEquiv' F σ u' u'').symm)ᴴ = 1
    rw [SymPlGH.OrderedCoordinateMatrix.ofEquiv_adj, SymPlGH.OrderedCoordinateMatrix.ofEquiv_trans,
      show (appendEquiv' F σ u' u'').symm.symm.trans (appendEquiv' F σ u' u'').symm = Equiv.refl _ from
        Equiv.ext fun z => (appendEquiv' F σ u' u'').symm_apply_apply z]
    exact SymPlGH.OrderedCoordinateMatrix.ofEquiv_refl
  rw [← Φ.map_adjoint, ← Φ.map_comp]
  have e : (⟨(appInv (F := F) σ u' u'').1 * (appInv (F := F) σ u' u'').1ᴴ,
      F.comp_mem (F.adjoint_mem (appInv (F := F) σ u' u'').2) (appInv (F := F) σ u' u'').2⟩ :
        F.homSpan (ofList σ (u' ++ u'')) (ofList σ (u' ++ u''))) = ⟨1, F.one_mem _⟩ := Subtype.ext h1
  rw [e, Φ.map_one]

include Ψ₁ in
/-- **The fibre value of a layer whose port atoms carry the identity is the identity.** -/
theorem fval_cfgLayer_one (hΨ₁ : ∀ k y, Ψ₁ (.inl (k, y)) =
      fun a c => (1 : Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ)) :
    ∀ (w : List (Fin n)) (m : ℕ) (a c : J₀), fval Φ σ Ψ₁ (cfgLayer u v port w m) a c = 1
  | [], _, _, _ => rfl
  | x :: w, m, a, c => by
    have hpiece : fval Φ σ Ψ₁
        (cond (port m) (PExpr.atom (Sum.inl (m, x)) : PExpr (CfgAtom n) (cfgInp u) (cfgOut v) [x] [x]) (.id [x])) =
        fun _ _ => 1 := by
      cases port m with
      | false => rfl
      | true => exact hΨ₁ m x
    have hrest : fval Φ σ Ψ₁ (cfgLayer u v port w (m + 1)) = fun _ _ => 1 :=
      funext fun a' => funext fun c' => fval_cfgLayer_one hΨ₁ w (m + 1) a' c'
    show Φ.map (appInv (F := F) σ [x] w) a c * Φ.J (ofList σ [x]) (ofList σ w) a c *
        relKron Φ (fval Φ σ Ψ₁ _) (fval Φ σ Ψ₁ (cfgLayer u v port w (m + 1))) a c *
        (Φ.J (ofList σ [x]) (ofList σ w) a c)ᴴ * (Φ.map (appInv (F := F) σ [x] w) a c)ᴴ = 1
    rw [hpiece, hrest]
    have hrel : relKron Φ (X := ofList σ [x]) (X' := ofList σ [x]) (Y := ofList σ w) (Y' := ofList σ w)
        (fun _ _ => 1) (fun _ _ => 1) a c = 1 := by
      simp only [relKron, Matrix.one_kronecker_one]
      exact Matrix.blockDiagonal'_one
    rw [hrel, Matrix.mul_one, Matrix.mul_assoc (Φ.map (appInv (F := F) σ [x] w) a c), (Φ.j_unitary _ _ a c).2,
      Matrix.mul_one, map_appInv_mul_conjTranspose]

include Ψ Ψ₁ in
/-- **The fibre value of a layer is the compression by the Kronecker embedding of the operator by position of its
ports.** -/
theorem fval_cfgLayer (hΨ : ∀ k y, Ψ (.inl (k, y)) = Q k y) (hΨ₁ : ∀ k y, Ψ₁ (.inl (k, y)) =
      fun a c => (1 : Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ))
    (w : List (Fin n)) (m : ℕ) (a c : J₀) :
    fval Φ σ Ψ (cfgLayer u v port w m) a c =
      (kronAt Φ σ w a c)ᴴ * posOp w (cfgFam Φ σ port Q m) * kronAt Φ σ w a c := by
  have h1 := lvalB_mul_fibreEmbΨ Φ σ Ψ (cfgLayer u v port w m) a c
  have h2 := lvalB_mul_fibreEmbΨ Φ σ Ψ₁ (cfgLayer u v port w m) a c
  rw [fval_cfgLayer_one Φ σ port Ψ₁ hΨ₁ w m a c, Matrix.mul_one] at h2
  rw [lvalB_cfgLayer Φ σ port Q Ψ Ψ₁ hΨ hΨ₁ w m, Matrix.mul_assoc, h2,
    liftPos_mul_fibreEmb Φ σ w _ (labelDiag_cfgFam Φ σ port Q m) a c] at h1
  have h3 := congrArg (fun M => (fibreEmb Φ σ w a c)ᴴ * M) h1
  simp only [← Matrix.mul_assoc, fibreEmb_gram, Matrix.one_mul] at h3
  exact h3.symm

/-- **The configured expression of a coupon with input word `u` and output word `v`**: the layer of its input ports,
the coupon, and the layer of its output ports, the positions of the output ports read after those of the input
word. -/
def cfgExpr (u v : List (Fin n)) (port_in portOut : ℕ → Bool) : PExpr (CfgAtom n) (cfgInp u) (cfgOut v) u v :=
  .comp (.comp (cfgLayer u v port_in u 0) (.atom (Sum.inr ()))) (cfgLayer u v portOut v u.length)

include Ψ Ψ₁ in
/-- **The fibre value of the configured expression of a coupon** is the coupon between the compressions of the
operators by position of its ports. -/
theorem fval_cfgExpr (port_in portOut : ℕ → Bool) (hΨ : ∀ k y, Ψ (.inl (k, y)) = Q k y)
    (hΨ₁ : ∀ k y, Ψ₁ (.inl (k, y)) =
      fun a c => (1 : Matrix (Φ.Idx (ofList σ [y]) a c) (Φ.Idx (ofList σ [y]) a c) ℂ)) (a c : J₀) :
    fval Φ σ Ψ (cfgExpr u v port_in portOut) a c =
      (kronAt Φ σ v a c)ᴴ * posOp v (cfgFam Φ σ portOut Q u.length) * kronAt Φ σ v a c * Ψ (.inr ()) a c *
        ((kronAt Φ σ u a c)ᴴ * posOp u (cfgFam Φ σ port_in Q 0) * kronAt Φ σ u a c) := by
  show fval Φ σ Ψ (cfgLayer u v portOut v u.length) a c *
    (Ψ (.inr ()) a c * fval Φ σ Ψ (cfgLayer u v port_in u 0) a c) = _
  rw [fval_cfgLayer Φ σ portOut Q Ψ Ψ₁ hΨ hΨ₁, fval_cfgLayer Φ σ port_in Q Ψ Ψ₁ hΨ hΨ₁]
  simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Ordinary.TypedRecord
