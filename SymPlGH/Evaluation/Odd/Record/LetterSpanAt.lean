module

public import SymPlGH.Evaluation.Odd.Record.ElemTensorAt
public import SymPlGH.Evaluation.Odd.Record.LetterSpan

/-!
# The letter elements over an abstract action and the expansions over them

Lemma 15.24 (at a cut, a spanning list of values in the supported neutral space is taken, and products followed by
balance span; the passage coefficients; the bounded exchange).

Over a neutral side `A`:

* `PhaseAction.oeOfL K X`: the open-end element of a right-linear column `X` of the word `K`, the neutral projection of
  its left extension (the outgoing frames are those of the unit-coordinate columns, `PhaseAction.frameAt_eq_oeOfL`);
  every open-end element is that of its column (`PhaseAction.oeOfL_col`);
* `PhaseAction.coordElAt b p`: the projected coordinate vectors `P_b(r_α ε_t)` of a letter; every open-end element of
  the letter is their combination with the coordinates of its column (`PhaseAction.oeOfL_eq_sum_coordElAt`), so any
  list of letter elements containing them spans the open-end elements over the field
  (`PhaseAction.span_of_coordElAt`);
* `PhaseAction.letterElAt cnt enum b g`: the letter elements, the outgoing frames `P ε_t` in the order `enum` below
  `cnt b`, then the projected coordinate vectors, then zero (`PhaseAction.letterElAt_frame`,
  `PhaseAction.letterElAt_span`, `PhaseAction.letterElAt_hspan`);
* every open-end element of a word `b w` is a combination of products of open-end elements of `b` and of `w`
  (`PhaseAction.mem_span_sTenAt`), hence of the products of letter elements along the word
  (`PhaseAction.mem_span_rten1At`);
* the expansions over the letter elements with coefficients in the field: the generator expansions
  (`PhaseAction.exists_genCoeffsAt`, `PhaseComp.exists_genTableAt`), the unit expansions
  (`PhaseComp.exists_unitCoeffsAt`) and the exchange tables of the symmetries (`PhaseComp.exists_exchTablesAt`); an
  actual map carries open-end elements to open-end elements (`PhaseComp.isOE_ocomp_actual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The transport of opened maps along equalities of their words, as a linear map. -/
def ocastLin {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') : R.OMap u v →ₗ[L.K] R.OMap u' v' where
  toFun := ocast R hu hv
  map_add' := ocast_add hu hv
  map_smul' := ocast_smul hu hv

/-- **The projection of the left extension of a column**, transported along equalities of the words: the linear map
`X ↦ P X̂`. -/
def projExtL {u w w' : List (Fin R.letters)} (P : R.OMap w w) (hu : [] = u) (hw : w = w') :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K →ₗ[L.K] R.OMap u w' :=
  (ocastLin hu hw).comp ((ocompL laws P).comp (leftExtendL laws))

/-- The projected extension of a vector is the cast of the projection composed with its left extension. -/
theorem projExtL_apply {u w w' : List (Fin R.letters)} (P : R.OMap w w) (hu : [] = u) (hw : w = w')
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    projExtL (laws := laws) P hu hw X =
      ocast R hu hw (ocomp laws P (leftExtend (R.regAlgebra laws) X : R.OMap [] w)) := rfl

namespace PhaseAction

variable {V : VerShared R laws} (A : PhaseAction V)

/-! ## The open-end element of a column -/

/-- **The open-end element of a right-linear column** `X` of the word `K`: the neutral projection of its left
extension, `P_K X̂`. -/
def oeOfL (K : List (Fin V.pieces)) :
    Matrix (R.Reg × WordIdx R.letterDim (A.nw K)) (R.Reg × Unit) L.K →ₗ[L.K] A.St K :=
  projExtL (laws := laws) (A.projWord K) A.nw_nil.symm rfl

/-- The open-end element of a vector over `K` is the projection onto the word of `K` composed with the left extension
of the vector. -/
theorem oeOfL_apply (K : List (Fin V.pieces)) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw K)) (R.Reg × Unit) L.K) :
    A.oeOfL K X =
      ocast R A.nw_nil.symm rfl (ocomp laws (A.projWord K) (leftExtend (R.regAlgebra laws) X : R.OMap [] (A.nw K))) :=
  rfl

variable {A}

/-- **The open-end element of a right-linear column is an open-end element.** -/
theorem isOE_oeOfL (hA : A.Laws) (K : List (Fin V.pieces))
    {X : Matrix (R.Reg × WordIdx R.letterDim (A.nw K)) (R.Reg × Unit) L.K} (hX : R.RightLinVec laws X) :
    A.IsOE K (A.oeOfL K X) := by
  have hP := hA.obimod_projWord K
  rw [oeOfL_apply]
  refine ⟨leftLinear_ocast _ _ (R.leftLinear_compNode laws hP.1 _),
    olin_ocast _ _ (olin_ocomp hP.2.2 (olin_leftExtend_state hX)), ?_⟩
  have e : ∀ f : R.OMap [] (A.nw K), ocast R A.nw_nil.symm rfl (ocomp laws (A.projWord K) f) =
      ocomp laws (A.projWord K) (ocast R A.nw_nil.symm rfl f) := fun f => ocast_ocomp laws A.nw_nil.symm rfl rfl _ _
  rw [e, ocomp_assoc, hA.projWord_idem]

/-- **The column of an open-end element is right-linear.** -/
theorem rightLinVec_col {K : List (Fin V.pieces)} {z : A.St K} (hz : A.IsOE K z) :
    R.RightLinVec laws (atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl z)) :=
  olin_ocast _ _ hz.2.1

/-- **Every open-end element is the open-end element of its column.** -/
theorem oeOfL_col {K : List (Fin V.pieces)} {z : A.St K} (hz : A.IsOE K z) :
    A.oeOfL K (atUnit (R.regAlgebra laws) (ocast R A.nw_nil rfl z)) = z := by
  have hl : R.LeftLinear (ocast R A.nw_nil rfl z) := leftLinear_ocast _ _ hz.1
  have e : ocast R A.nw_nil rfl (ocomp laws (A.projWord K) z) =
      ocomp laws (A.projWord K) (ocast R A.nw_nil rfl z) := ocast_ocomp laws A.nw_nil rfl rfl _ _
  rw [oeOfL_apply, ← R.eq_leftExtend_atUnit laws hl, ← e, hz.2.2, ocast_ocast]
  rfl

/-! ## The projected coordinate vectors -/

variable (A)

/-- The number of coordinate vectors `r_α ε_t` of the letter `b`. -/
abbrev dimCAt (b : Fin V.pieces) : ℕ := Fintype.card (R.Reg × WordIdx R.letterDim (A.nw [b]))

/-- The enumeration of the coordinate vectors of the letter `b`. -/
def enumCAt (b : Fin V.pieces) : Fin (A.dimCAt b) ≃ R.Reg × WordIdx R.letterDim (A.nw [b]) :=
  (Fintype.equivFin _).symm

/-- **The projected coordinate vector** `P_b(r_α ε_t)` at the coordinate `p = (α, t)` of the letter `b`. -/
def coordElAt (b : Fin V.pieces) (p : R.Reg × WordIdx R.letterDim (A.nw [b])) : A.St [b] :=
  A.oeOfL [b] (RightLinVec.extend laws (wordPassage (R.refPassage laws) (A.nw [b])) (Pi.single p 1))

variable {A}

/-- Every coordinate element of a one-piece word is an open-end element. -/
theorem isOE_coordElAt (hA : A.Laws) (b : Fin V.pieces) (p : R.Reg × WordIdx R.letterDim (A.nw [b])) :
    A.IsOE [b] (A.coordElAt b p) :=
  isOE_oeOfL hA [b] (RightLinVec.rightLin_extend laws _ _)

/-- **An open-end element of a letter is the combination of the projected coordinate vectors** with the coordinates
of its column. -/
theorem oeOfL_eq_sum_coordElAt (b : Fin V.pieces)
    {X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K} (hX : R.RightLinVec laws X) :
    A.oeOfL [b] X = ∑ p, RightLinVec.value X p • A.coordElAt b p := by
  have hv : RightLinVec.value X =
      ∑ p, RightLinVec.value X p • (Pi.single p 1 : R.Reg × WordIdx R.letterDim (A.nw [b]) → L.K) := by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [RightLinVec.rightLin_eq_extend laws _ X hX, hv, RightLinVec.extend_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [RightLinVec.extend_smul, map_smul]
  rfl

/-- **Letter elements containing the projected coordinate vectors span the open-end elements of a letter** over the
field. -/
theorem span_of_coordElAt {d : ℕ} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hc : ∀ b p, ∃ g < d, xs b g = A.coordElAt b p) (b : Fin V.pieces)
    (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < d, y = xs b g} := by
  rw [oeOfL_eq_sum_coordElAt b hX]
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨g, hg, he⟩ := hc b p
  exact ⟨g, hg, he.symm⟩

/-! ## The letter elements -/

section Letters

variable (A) (cnt : Fin V.pieces → ℕ) (enum : ∀ b, Fin (cnt b) ≃ WordIdx R.letterDim (A.nw [b]))

/-- **The letter elements of the letter `b`** (Lemma 15.24, a field-spanning list on the outgoing mover): the frame
`P ε_t` in the order `enum` for `g < cnt b`, then the projected coordinate vectors `P(r_α ε_t)`, then zero. -/
def letterElAt (b : Fin V.pieces) (g : ℕ) : A.St [b] :=
  if h : g < cnt b then A.frameAt b (enum b ⟨g, h⟩)
  else if h' : g - cnt b < A.dimCAt b then A.coordElAt b (A.enumCAt b ⟨g - cnt b, h'⟩) else 0

/-- **The number of letter elements**: more than `cnt b + dim C_b` for every letter `b`. -/
def letterElCountAt : ℕ := Finset.univ.sup (fun b : Fin V.pieces => cnt b + A.dimCAt b) + 1

variable {A cnt}

/-- **The first letter elements are the frames.** -/
theorem letterElAt_frame (b : Fin V.pieces) (g : ℕ) (hg : g < cnt b) :
    A.letterElAt cnt enum b g = A.frameAt b (enum b ⟨g, hg⟩) := by
  rw [letterElAt, dite_eq_left hg]

/-- **The letter elements are open-end elements.** -/
theorem isOE_letterElAt (hA : A.Laws) (b : Fin V.pieces) (g : ℕ) : A.IsOE [b] (A.letterElAt cnt enum b g) := by
  unfold letterElAt
  split_ifs
  · exact isOE_frameAt hA b _
  · exact isOE_coordElAt hA b _
  · exact isOE_zero [b]

/-- **The letter elements of a letter span its open-end elements** when there are at least `cnt b + dim C_b` of them. -/
theorem letterElAt_span {d : ℕ} (hd : ∀ b, cnt b + A.dimCAt b ≤ d) (b : Fin V.pieces)
    (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K) (hX : R.RightLinVec laws X) :
    A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < d, y = A.letterElAt cnt enum b g} := by
  refine span_of_coordElAt (fun b p => ?_) b X hX
  have hk := ((A.enumCAt b).symm p).isLt
  have hdb := hd b
  refine ⟨cnt b + ((A.enumCAt b).symm p : ℕ), by omega, ?_⟩
  have h1 : ¬ (cnt b + ((A.enumCAt b).symm p : ℕ) < cnt b) := by omega
  have h2 : cnt b + ((A.enumCAt b).symm p : ℕ) - cnt b < A.dimCAt b := by omega
  rw [letterElAt, dite_eq_right h1, dite_eq_left h2]
  have hf : (⟨cnt b + ((A.enumCAt b).symm p : ℕ) - cnt b, h2⟩ : Fin (A.dimCAt b)) = (A.enumCAt b).symm p :=
    Fin.ext (by simp)
  rw [hf, Equiv.apply_symm_apply]

variable (A cnt) in
/-- The offset of a piece plus its coordinate dimension is at most the letter element count. -/
theorem add_dimCAt_le (b : Fin V.pieces) : cnt b + A.dimCAt b ≤ A.letterElCountAt cnt :=
  (Finset.le_sup (f := fun b : Fin V.pieces => cnt b + A.dimCAt b) (Finset.mem_univ b)).trans (Nat.le_succ _)

variable (A cnt) in
/-- The letter element count is positive. -/
theorem letterElCountAt_pos : 0 < A.letterElCountAt cnt := Nat.succ_pos _

/-- **The letter elements span the open-end elements of every letter** (`letterElAt_span` at `letterElCountAt`). -/
theorem letterElAt_hspan (b : Fin V.pieces) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K)
    (hX : R.RightLinVec laws X) :
    A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < A.letterElCountAt cnt, y = A.letterElAt cnt enum b g} :=
  letterElAt_span enum (fun b => add_dimCAt_le A cnt b) b X hX

end Letters

/-! ## Products of letter elements span -/

variable (A) in
/-- The tensor product of elements as a bilinear map. -/
def sTenBil (K K' : List (Fin V.pieces)) : A.St K →ₗ[L.K] A.St K' →ₗ[L.K] A.St (K ++ K') :=
  LinearMap.mk₂ L.K (fun x y => A.sTen x y) (fun x x' y => sTen_add_left x x' y)
    (fun c x y => sTen_smul_left c x y) (fun x y y' => sTen_add_right x y y') (fun c x y => sTen_smul_right c x y)

/-- **An open-end element of a word `b w` is a combination of products of open-end elements of `b`
and `w`** (Lemma 15.24; at a cut, products followed by balance span): of the open-end elements of
right-linear columns. -/
theorem mem_span_sTenAt (hA : A.Laws) (b : Fin V.pieces) (w : List (Fin V.pieces)) {z : A.St (b :: w)}
    (hz : A.IsOE (b :: w) z) :
    z ∈ Submodule.span L.K ((fun X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K ×
        Matrix (R.Reg × WordIdx R.letterDim (A.nw w)) (R.Reg × Unit) L.K =>
          A.sTen (A.oeOfL [b] X.1) (A.oeOfL w X.2)) ''
      (RightLinVec.RL laws (A.nw [b]) ×ˢ RightLinVec.RL laws (A.nw w))) := by
  have e : A.nw (b :: w) = A.nw [b] ++ A.nw w := A.nw_append [b] w
  have hP : A.projWord (b :: w) =
      ocast R e.symm e.symm (otensor laws (A.projWord [b]) (A.projWord w)) := hA.projWord_append [b] w
  have hzP : ocomp laws (otensor laws (A.projWord [b]) (A.projWord w)) (ocast R A.nw_nil e z) =
      ocast R A.nw_nil e z := by
    have h1 := congrArg (ocast R A.nw_nil e) hz.2.2
    rw [hP, ocast_ocomp laws A.nw_nil e e, ocast_ocast] at h1
    exact h1
  have hl : R.LeftLinear (ocast R A.nw_nil e z) := leftLinear_ocast _ _ hz.1
  have hΦz : projExtL (laws := laws) (otensor laws (A.projWord [b]) (A.projWord w)) A.nw_nil.symm e.symm
      (atUnit (R.regAlgebra laws) (ocast R A.nw_nil e z)) = z := by
    rw [projExtL_apply, ← R.eq_leftExtend_atUnit laws hl, hzP, ocast_ocast]
    rfl
  have hY : R.RightLinVec laws (atUnit (R.regAlgebra laws) (ocast R A.nw_nil e z)) := olin_ocast _ _ hz.2.1
  have hmem := Submodule.mem_map_of_mem
    (f := projExtL (laws := laws) (otensor laws (A.projWord [b]) (A.projWord w)) A.nw_nil.symm e.symm)
    (RightLinVec.mem_span_chainComp laws (A.nw [b]) (A.nw w) _ hY)
  rw [Submodule.map_span, hΦz] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
  refine ⟨(X₁, X₂), ⟨h₁, h₂⟩, ?_⟩
  have hX : (leftExtend (R.regAlgebra laws) (R.chainComp X₁ X₂) : R.OMap [] (A.nw [b] ++ A.nw w)) =
      otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw [b]))
        (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw w)) := by
    rw [chainComp_eq_atUnit (laws := laws) X₁ X₂]
    exact (R.eq_leftExtend_atUnit laws (leftLinear_otensor laws _ _)).symm
  have hT := otensor_ocomp laws (A.projWord [b]) (A.projWord w)
    (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw [b]))
    (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw w)) (olin_leftExtend_state h₁)
    (hA.obimod_projWord w).2.1
  apply eq_of_heq
  have h1 : HEq (A.sTen (A.oeOfL [b] X₁) (A.oeOfL w X₂))
      (otensor laws (ocomp laws (A.projWord [b]) (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw [b])))
        (ocomp laws (A.projWord w) (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw w)))) := by
    rw [oeOfL_apply, oeOfL_apply]
    unfold sTen
    exact (heq_ocast _ _ _).trans (heq_otensor A.nw_nil rfl A.nw_nil rfl (heq_ocast _ _ _) (heq_ocast _ _ _))
  have h2 : HEq (projExtL (laws := laws) (otensor laws (A.projWord [b]) (A.projWord w)) A.nw_nil.symm e.symm
      (R.chainComp X₁ X₂))
      (otensor laws (ocomp laws (A.projWord [b]) (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (A.nw [b])))
        (ocomp laws (A.projWord w) (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] (A.nw w)))) := by
    rw [projExtL_apply, hX, hT]
    exact heq_ocast _ _ _
  exact h1.trans h2.symm

/-- **Every open-end element of a word is a combination of the products of letter elements** (Lemma 15.24; at a cut,
products followed by balance span), given that the letter elements `xs b g`, `g < d`, of every letter span its
open-end elements: the products `x_{h_0} ⊗ (x_{h_1} ⊗ ⋯)` over the multi-indices of the length of the word. -/
theorem mem_span_rten1At (hA : A.Laws) {d : ℕ} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hspan : ∀ (b : Fin V.pieces) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K),
      R.RightLinVec laws X → A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < d, y = xs b g}) :
    ∀ (w : List (Fin V.pieces)) (b : Fin V.pieces) {z : A.St (b :: w)}, A.IsOE (b :: w) z →
      z ∈ Submodule.span L.K {y | ∃ h ∈ CChain.idxs d (w.length + 1), y = A.rten1 xs b w h}
  | [], b, z, hz => by
    rw [← oeOfL_col hz]
    refine Submodule.span_mono ?_ (hspan b _ (rightLinVec_col hz))
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨[g], (CChain.mem_idxs_iff d 1 [g]).2 ⟨rfl, by simpa using hg⟩, rfl⟩
  | c :: w, b, z, hz => by
    refine Submodule.span_le.2 ?_ (mem_span_sTenAt hA b (c :: w) hz)
    rintro _ ⟨⟨X₁, X₂⟩, ⟨h₁, h₂⟩, rfl⟩
    have hB := mem_span_rten1At hA hspan w c (isOE_oeOfL hA (c :: w) h₂)
    have hm2 := Submodule.apply_mem_map₂ (sTenBil A [b] (c :: w)) (hspan b X₁ h₁) hB
    rw [Submodule.map₂_span_span] at hm2
    refine Submodule.span_mono ?_ hm2
    rintro _ ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, rfl⟩
    obtain ⟨hl, hlt⟩ := (CChain.mem_idxs_iff d _ h).1 hh
    refine ⟨g :: h, (CChain.mem_idxs_iff d _ _).2 ⟨by simp [hl], fun x hx => ?_⟩, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hg
    · exact hlt x hx

/-- **The generator expansions** (Section 15): every open-end element of a word `b w`, in particular the state of a
generator, is a combination of the products of letter elements along the word, with the coefficients indexed by the
codes of the multi-indices. -/
theorem exists_genCoeffsAt (hA : A.Laws) {d : ℕ} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hspan : ∀ (b : Fin V.pieces) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K),
      R.RightLinVec laws X → A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < d, y = xs b g})
    (b : Fin V.pieces) (w : List (Fin V.pieces)) {z : A.St (b :: w)} (hz : A.IsOE (b :: w) z) :
    ∃ β : List L.K, β.length = d ^ (w.length + 1) ∧
      z = ((CChain.idxs d (w.length + 1)).map fun h => β.getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum := by
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_span _ (CChain.nodup_idxs d _) (A.rten1 xs b w)
    (mem_span_rten1At hA hspan w b hz)
  refine ⟨(List.range (d ^ (w.length + 1))).map fun k => c (CChain.decodeIdx d (w.length + 1) k), by simp, ?_⟩
  rw [hc]
  refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
  obtain ⟨hl, hlt⟩ := (CChain.mem_idxs_iff d _ h).1 hh
  have hlt' : CChain.codeOf d h < d ^ (w.length + 1) := hl ▸ CChain.codeOf_lt d h hlt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt']
  simp only [Option.map_some, Option.getD_some]
  rw [← hl, CChain.decodeIdx_codeOf d h hlt]

end PhaseAction

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **An actual map carries open-end elements to open-end elements.** -/
theorem isOE_ocomp_actual (hA : A.Laws) {K K' : List (Fin V.pieces)} {f : R.OMap (A.nw K) (A.nw K')}
    (hf : f ∈ C.actual K K') {x : A.St K} (hx : A.IsOE K x) : A.IsOE K' (ocomp laws f x) := by
  have hb := C.actual_bimodule f hf
  refine ⟨R.leftLinear_compNode laws hb.1 _, olin_ocomp hb.2.2 hx.2.1, ?_⟩
  rw [ocomp_assoc, (PhaseWire.projWord_comp_actual hA hf).1]

variable (C)

/-- **The unit expansions** (Section 15): the unit state of every letter is a combination of its letter elements. -/
theorem exists_unitCoeffsAt (hA : A.Laws) {d : ℕ} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hspan : ∀ (b : Fin V.pieces) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K),
      R.RightLinVec laws X → A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < d, y = xs b g}) :
    ∃ ue : Fin V.pieces → List L.K, (∀ b, (ue b).length = d) ∧
      ∀ b, ∑ g ∈ Finset.range d, (ue b).getD g 0 • xs b g = (NMor.unitWord C [b]).1 := by
  have key : ∀ b, ∃ c : ℕ → L.K,
      (NMor.unitWord C [b]).1 = ((List.range d).map fun g => c g • xs b g).sum := by
    intro b
    have hm := PhaseAction.mem_span_rten1At hA hspan [] b (isOE_nmor hA (NMor.unitWord C [b]))
    refine exists_coeffs_of_mem_span (List.range d) List.nodup_range (xs b) (Submodule.span_mono ?_ hm)
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨hl, hlt⟩ := (CChain.mem_idxs_iff d _ h).1 hh
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hl)
    exact ⟨g, List.mem_range.2 (hlt g List.mem_cons_self), rfl⟩
  choose c hc using key
  refine ⟨fun b => (List.range d).map (c b), fun b => by simp, fun b => ?_⟩
  rw [hc b, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hg)]
  rfl

/-- **The exchange tables** (Lemma 15.24, the bounded exchange): the symmetry of two letter elements at the member is a
combination of the exchanged products of letter elements, with coefficients in the field. -/
theorem exists_exchTablesAt (hA : A.Laws) {d : ℕ} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hxs : ∀ b g, A.IsOE [b] (xs b g))
    (hspan : ∀ (b : Fin V.pieces) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K),
      R.RightLinVec laws X → A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < d, y = xs b g}) :
    ∃ Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K, ∀ α γ g h, g < d → h < d →
      ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
        ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
          Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum := by
  have key : ∀ α γ g h, ∃ e : ℕ × ℕ → L.K, ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((((List.range d).flatMap fun h' => (List.range d).map fun g' => (h', g'))).map fun p =>
        e p • A.sTen (xs γ p.1) (xs α p.2)).sum := by
    intro α γ g h
    have hz : A.IsOE [γ, α] (ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h))) :=
      isOE_ocomp_actual hA (NMor.symm C α γ).2 (PhaseAction.isOE_sTen hA (hxs α g) (hxs γ h))
    have hm := PhaseAction.mem_span_rten1At hA hspan [α] γ hz
    refine exists_coeffs_of_mem_span _ (List.nodup_range.product List.nodup_range)
      (fun p => A.sTen (xs γ p.1) (xs α p.2)) (Submodule.span_mono ?_ hm)
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hl, hlt⟩ := (CChain.mem_idxs_iff d _ k).1 hk
    obtain ⟨h', g', rfl⟩ := List.length_eq_two.1 (by simpa using hl)
    exact ⟨(h', g'), List.mem_flatMap.2 ⟨h', List.mem_range.2 (hlt h' (by simp)),
      List.mem_map.2 ⟨g', List.mem_range.2 (hlt g' (by simp)), rfl⟩⟩, rfl⟩
  choose e he using key
  refine ⟨fun α γ g h h' g' => e α γ g h (h', g'), fun α γ g h _ _ => ?_⟩
  rw [he α γ g h, List.map_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- **The generator expansions of a list of coloured generators** (Section 15): for every generator of a nonempty word
`b w`, its state is a combination of the products of letter elements along the word. -/
theorem exists_genTableAt (hA : A.Laws) {d : ℕ} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (hspan : ∀ (b : Fin V.pieces) (X : Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × Unit) L.K),
      R.RightLinVec laws X → A.oeOfL [b] X ∈ Submodule.span L.K {y | ∃ g < d, y = xs b g})
    (Cl : Type) (letterOf : Cl → Fin V.pieces) :
    ∃ β : C.ColouredGen Cl letterOf → List L.K, (∀ g, g.word ≠ [] → (β g).length = d ^ g.word.length) ∧
      ∀ g (b : Fin V.pieces) (w : List (Fin V.pieces)) (hw : g.word = b :: w),
        A.castW hw g.state.1 = ((CChain.idxs d (w.length + 1)).map fun h =>
          (β g).getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum := by
  have key : ∀ g : C.ColouredGen Cl letterOf, ∃ β : List L.K, (g.word ≠ [] → β.length = d ^ g.word.length) ∧
      ∀ (b : Fin V.pieces) (w : List (Fin V.pieces)) (hw : g.word = b :: w),
        A.castW hw g.state.1 = ((CChain.idxs d (w.length + 1)).map fun h =>
          β.getD (CChain.codeOf d h) 0 • A.rten1 xs b w h).sum := by
    rintro ⟨word, colour, colour_letter, state⟩
    cases word with
    | nil => exact ⟨[], fun h => absurd rfl h, fun b w hw => absurd hw.symm (List.cons_ne_nil b w)⟩
    | cons a w =>
      obtain ⟨β, hβ, hz⟩ := PhaseAction.exists_genCoeffsAt hA hspan a w (isOE_nmor hA state)
      refine ⟨β, fun _ => hβ, fun b' w' hw => ?_⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      exact hz
  choose β hβ using key
  exact ⟨β, fun g hg => (hβ g).1 hg, fun g b w hw => (hβ g).2 b w hw⟩

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
