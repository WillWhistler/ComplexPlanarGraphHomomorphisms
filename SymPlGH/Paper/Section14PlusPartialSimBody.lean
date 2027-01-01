module

public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Even.Direct.Route.RouteStepFacts
public import SymPlGH.Paper.Section14DiscBitsBasic

/-!
# The discs and legs of a single disc simulate as the disc (proof of Lemma 14.36)

The parts of a disc that is no local tensor in a port (`discParts`) put the disc into a construction (C1) alone: its
term followed by the identity of the empty word (`Body.term (.disc Δ .nil)`). A compressed expression simulated by the
flattened term of the disc is simulated by the flattened term of this construction (`ptSim_body_of_disc`).

* `appendNilEquiv_apply`, `heq_submatrix_appendNilEquiv`: the index of `v ++ []` is the index of `v`, read by a cast;
* `keyCodesL_tensor_left`: the codes of a valuation at the left arm of a tensor product whose variables are those of
  its left arm are those of the left arm at its lift;
* `plusPTData_occMove_one`: the list `1` is kept at every lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

attribute [local instance] Classical.propDecidable

section Generic

variable {n : ℕ} {S : CouponSignature n}

theorem cast_wordIdx_cons {dim : Fin n → ℕ} (a : Fin n) {w w' : List (Fin n)} (h : w = w')
    (y : WordIdx dim (a :: w)) :
    cast (congrArg (WordIdx dim) (congrArg (a :: ·) h)) y = (y.1, cast (congrArg (WordIdx dim) h) y.2) := by
  subst h
  rfl

/-- **The index of `v ++ []` read as an index of `v` is its cast.** -/
theorem appendNilEquiv_apply (dim : Fin n → ℕ) : ∀ (v : List (Fin n)) (x : WordIdx dim (v ++ [])),
    appendNilEquiv dim v x = cast (congrArg (WordIdx dim) (List.append_nil v)) x
  | [], _ => rfl
  | a :: u, x => by
      have ih := appendNilEquiv_apply dim u x.2
      show ((x.1, (appendEquiv dim u [] x.2).1) : WordIdx dim (a :: u)) = _
      rw [show (appendEquiv dim u [] x.2).1 = appendNilEquiv dim u x.2 from rfl, ih]
      exact (cast_wordIdx_cons a (List.append_nil u) x).symm

theorem heq_submatrix_cast {dim : Fin n → ℕ} {Λ K : Type} {v v' u u' : List (Fin n)} (hv : v' = v) (hu : u' = u)
    (M : Matrix (Λ × WordIdx dim v) (Λ × WordIdx dim u) K) :
    HEq (M.submatrix (fun p : Λ × WordIdx dim v' => (p.1, cast (congrArg (WordIdx dim) hv) p.2))
      (fun q : Λ × WordIdx dim u' => (q.1, cast (congrArg (WordIdx dim) hu) q.2))) M := by
  subst hv hu
  rfl

/-- **A matrix read through `v ++ [] = v` and `u ++ [] = u` is the matrix.** -/
theorem heq_submatrix_appendNilEquiv {dim : Fin n → ℕ} {Λ K : Type} {u v : List (Fin n)}
    (M : Matrix (Λ × WordIdx dim v) (Λ × WordIdx dim u) K) :
    HEq (M.submatrix (Equiv.prodCongr (Equiv.refl Λ) (appendNilEquiv dim v))
      (Equiv.prodCongr (Equiv.refl Λ) (appendNilEquiv dim u))) M := by
  have h1 : (⇑(Equiv.prodCongr (Equiv.refl Λ) (appendNilEquiv dim v)) : Λ × WordIdx dim (v ++ []) → Λ × WordIdx dim v) =
      fun p => (p.1, cast (congrArg (WordIdx dim) (List.append_nil v)) p.2) := by
    funext p
    show (p.1, appendNilEquiv dim v p.2) = _
    rw [appendNilEquiv_apply]
  have h2 : (⇑(Equiv.prodCongr (Equiv.refl Λ) (appendNilEquiv dim u)) : Λ × WordIdx dim (u ++ []) → Λ × WordIdx dim u) =
      fun p => (p.1, cast (congrArg (WordIdx dim) (List.append_nil u)) p.2) := by
    funext p
    show (p.1, appendNilEquiv dim u p.2) = _
    rw [appendNilEquiv_apply]
  rw [h1, h2]
  exact heq_submatrix_cast (List.append_nil v) (List.append_nil u) M

variable {d : ℕ}

theorem coordCoupon_tensor_arm {u v u' v' : List (Fin n)} (e : Expr S u v) (g : Expr S u' v') {j : ℕ}
    (hj : j < Expr.arity e) : Expr.coordCoupon (Expr.tensor e g) (1 + j) = Expr.coordCoupon e j := by
  rw [Nat.add_comm, Expr.coordCoupon]
  simp only [hj, ↓reduceIte]

/-- **The codes of a valuation at the left arm of a tensor product** whose variables are those of its left arm, shifted
by the root: those of the left arm at its lift. -/
theorem keyCodesL_tensor_left (Dt : PTData S d) (ρ : Dt.H) {u v u' v' : List (Fin n)} (e : Expr S u v)
    (g : Expr S u' v') (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) {ps : List ℕ} (hnd : ps.Nodup)
    (hps : ∀ p ∈ ps, p < Expr.arity e) :
    cArmL e (Dt.keyCodesL ρ (Expr.tensor e g) α ks (ps.map (· + 1))) =
      Dt.keyCodesL (@leftLift n Dt.H Dt.grp Dt.σ v' ρ) e α ks ps := by
  funext j
  unfold cArmL
  by_cases hj : j < Expr.arity e
  · simp only [hj, ↓reduceIte]
    unfold PTData.keyCodesL
    have hiff : (∃ m : ℕ, (ps.map (· + 1))[m]? = some (1 + j)) ↔ ∃ m : ℕ, ps[m]? = some j := by
      simp only [List.getElem?_map, Option.map_eq_some_iff]
      exact ⟨fun ⟨m, a, ha, he⟩ => ⟨m, by rw [ha, show a = j by omega]⟩, fun ⟨m, hm⟩ => ⟨m, j, hm, by omega⟩⟩
    by_cases h : ∃ m : ℕ, ps[m]? = some j
    · have h' := hiff.mpr h
      simp only [h, h', ↓reduceDIte]
      have hsame : Classical.choose h' = Classical.choose h := by
        have e1 : (ps[Classical.choose h']?).map (· + 1) = some (1 + j) := by
          rw [← List.getElem?_map]
          exact Classical.choose_spec h'
        have e2 := Classical.choose_spec h
        obtain ⟨a, ha, hae⟩ := Option.map_eq_some_iff.mp e1
        have ha' : a = j := by omega
        rw [ha'] at ha
        exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp ha).1 hnd).mp (ha.trans e2.symm)
      rw [hsame]
      congr 1
      funext x
      rw [coordCoupon_tensor_arm e g hj]
      congr 2
      let _ := Dt.grp
      exact coordLift_tensor_left Dt.σ ρ e g hj
    · have h' : ¬ ∃ m : ℕ, (ps.map (· + 1))[m]? = some (1 + j) := fun h' => h (hiff.mp h')
      simp only [h, h', ↓reduceDIte]
  · simp only [hj, ↓reduceIte]
    unfold PTData.keyCodesL
    symm
    rw [dite_eq_right_iff]
    rintro ⟨m, hm⟩
    exfalso
    have hl := List.getElem?_eq_some_iff.mp hm
    have := hps _ (List.getElem_mem hl.1)
    rw [hl.2] at this
    exact hj this

theorem keyCodesL_tensor_root (Dt : PTData S d) (ρ : Dt.H) {u v u' v' : List (Fin n)} (e : Expr S u v)
    (g : Expr S u' v') (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) (ps : List ℕ) :
    Dt.keyCodesL ρ (Expr.tensor e g) α ks (ps.map (· + 1)) 0 = none := by
  unfold PTData.keyCodesL
  rw [dite_eq_right_iff]
  rintro ⟨m, hm⟩
  exfalso
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hm
  obtain ⟨a, -, ha⟩ := hm
  omega

theorem keyCodesL_tensor_right (Dt : PTData S d) (ρ : Dt.H) {u v u' v' : List (Fin n)} (e : Expr S u v)
    (g : Expr S u' v') (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) {ps : List ℕ}
    (hps : ∀ p ∈ ps, p < Expr.arity e) (j : ℕ) :
    cArmR e (Dt.keyCodesL ρ (Expr.tensor e g) α ks (ps.map (· + 1))) j = none := by
  unfold cArmR PTData.keyCodesL
  rw [dite_eq_right_iff]
  rintro ⟨m, hm⟩
  exfalso
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hm
  obtain ⟨a, ha, hae⟩ := hm
  have := hps a (List.mem_of_getElem? ha)
  omega

end Generic

/-! ## The list `1` at every lift -/

section One

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The list `1` is kept at every lift.** -/
theorem plusPTData_occMove_one (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusPTData X R ex).occMove l (textLabelCode (plusTDatum X R ex) 1) = textLabelCode (plusTDatum X R ex) 1 := by
  have h : ∃ g, textLabelCode (plusTDatum X R ex) g = textLabelCode (plusTDatum X R ex) 1 := ⟨1, rfl⟩
  show (if h : ∃ g, textLabelCode (plusTDatum X R ex) g = textLabelCode (plusTDatum X R ex) 1 then
      textLabelCode (plusTDatum X R ex) (plusAct X R ex l (Classical.choose h))
    else textLabelCode (plusTDatum X R ex) 1) = _
  simp only [h, ↓reduceDIte]
  rw [(textLabelCode (plusTDatum X R ex)).injective (Classical.choose_spec h),
    act_one_of_slotTwist (plusSlotTwist X R ex) l]

end One

/-! ## The construction (C1) of a single disc -/

section Body

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **A compressed expression simulated by the flattened term of a disc is simulated by the flattened term of the
construction (C1) of the disc alone** (the term of the disc followed by the identity of the empty word), with the same
keys. -/
theorem ptSim_body_of_disc (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature)
    (A : Set (PlusVarKey → Option (Fin d))) (x : CExpr P.R.signature) (kT kD : List PlusVarKey)
    (Δ : Disc Letter (Section14Composite.Piece P))
    (h : PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) kD) :
    PTSim Dt X (Cat.plusProgram ws) A x kT (flatten Cat ws (Body.term (plusKinds Cat ws) (.disc Δ .nil))) kD := by
  intro uT vT uD vD eT eD psT psD hT hD
  have hflat : flatten Cat ws (Body.term (plusKinds Cat ws) (.disc Δ .nil)) =
      .tensor (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) (.identity (Cat.emptyAddr ws, false)) := rfl
  rw [hflat] at hD
  simp only [CExpr.expandVars] at hD
  split at hD
  · rename_i u1 v1 e1 p1 u2 v2 e2 p2 h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨hs2, rfl⟩ := h2
    cases hs2
    simp only [Option.some.injEq, Prod.mk.injEq, List.map_nil, List.append_nil] at hD
    obtain ⟨hsD, rfl⟩ := hD
    cases hsD
    generalize hw : (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)).map X.letterOf = w at *
    have hw0 : w = [] := by rw [← hw, portWordAt_emptyAddr]; rfl
    subst hw0
    obtain ⟨hu, hv, ha, hb⟩ := h uT vT u1 v1 eT e1 psT p1 hT h1
    have hspec := CExpr.expandVars_spec X (Cat.plusProgram ws) _ h1
    have hnd : p1.Nodup := hspec.1.imp ne_of_lt
    have hden : ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
        Dt.den ρ (Expr.tensor e1 (Expr.id [])) (Dt.keyCodesL ρ (Expr.tensor e1 (Expr.id [])) α kD (p1.map (· + 1))) =
          (Dt.den ρ e1 (Dt.keyCodesL ρ e1 α kD p1)).submatrix
            (Equiv.prodCongr (Equiv.refl _) (appendNilEquiv Dt.dim v1))
            (Equiv.prodCongr (Equiv.refl _) (appendNilEquiv Dt.dim u1)) := by
      intro ρ α
      let _ := Dt.grp
      have hL := keyCodesL_tensor_left Dt ρ e1 (Expr.id []) α kD hnd hspec.2
      rw [leftLift_nil] at hL
      unfold PTData.den
      rw [partDen_tensor_one_right Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
        Dt.readers_complete ρ e1 (Expr.id []) rfl _ (keyCodesL_tensor_root Dt ρ e1 (Expr.id []) α kD p1)
        (keyCodesL_tensor_right Dt ρ e1 (Expr.id []) α kD hspec.2), hL]
    refine ⟨hu.trans (List.append_nil _).symm, hv.trans (List.append_nil _).symm, fun ρ α hα => ?_, fun ρ α hne => ?_⟩
    · rw [hden]
      exact (ha ρ α hα).trans (heq_submatrix_appendNilEquiv _).symm
    · rw [hden] at hne
      refine hb ρ α fun h0 => hne ?_
      rw [h0]
      rfl
  · exact absurd hD (by simp)

end Body

end SymPlGH.Paper.Section14Record
