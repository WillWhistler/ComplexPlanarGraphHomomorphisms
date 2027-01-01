module

public import SymPlGH.Paper.WireSystemRouteBoxClosures
public import SymPlGH.Even.Direct.White.WhitePetalFuseWords
public import SymPlGH.Even.Direct.White.WhitePetalFuseNode

/-!
# The juxtaposition of boxes

At the wire system that finite type provides at the matrix of the datum, the boxes are closed under juxtaposition
(Lemma 14.13, the operations on boxes; the paragraph "Boxes" of the proof of Lemma 14.23): the tensor product of
boxes on `Y₁` and `Y₂` is a box on `Y₁ Y₂` (`IsBox.juxtapose`). The form of the product of two base-vector forms
`J₁(β_{N₁'} ⊗ β_{N₁})` and `J₂(β_{N₂'} ⊗ β_{N₂})` is `(J₁ ⊗ J₂)` composed with a map of the system from the string of
one vacuum of each side to the string of the four (`exists_gather`): the right vacuum of the second form is carried
past the left vacuum of the first by the inverse of a transport `β`, and the two vacua of each side are split from
the vacuum of their product current by the adjoint `R*` of the product (Section 14, the two families of maps of the
system).

The gathering map is the normalisation of a list of vacua of the fusion of the even evaluation, read at
the word program of the vacuum letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
  {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
    {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-! ## The table dimensions and the old dimensions -/

theorem valid_alphabet_of_old {W : Word} (old : ∀ a ∈ W, a.1 ∈ (𝕋).oldLetters) {l : List ℕ}
    (valid : Valid (𝕋).old.dim W l) : Valid (𝕋).alphabet.dim W l := by
  induction W generalizing l with
  | nil => cases valid; exact List.Forall₂.nil
  | cons x W ih =>
      cases valid with
      | cons hd tl =>
          refine List.Forall₂.cons ?_ (ih (fun b hb => old b (List.mem_cons_of_mem x hb)) tl)
          rw [(𝕋).dim_old (old x List.mem_cons_self)]
          exact hd

theorem isNaturalMap_old_of_alphabet {s : Bool} {U V : Word} (oldU : ∀ a ∈ U, a.1 ∈ (𝕋).oldLetters)
    (oldV : ∀ a ∈ V, a.1 ∈ (𝕋).oldLetters) {f : List ℕ → List ℕ → (routeLetters X).K.K}
    (nat : IsNaturalMap (𝕋).alphabet.dim (𝕋).q ((𝕋).pass s) U V f) :
    IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) U V f := by
  intro i j hi hj y' x vy vx
  rw [← (𝕋).sumOver_old_dim V oldV, ← (𝕋).sumOver_old_dim U oldU]
  exact nat i j hi hj y' x (valid_alphabet_of_old oldV vy) (valid_alphabet_of_old oldU vx)

/-- The string of base vectors of a list of vacua of both banks consists of old letters. -/
theorem baseWord_old {vs : List ℕ} (hv : ∀ ω ∈ vs, ∃ s, ω ∈ (𝕋).vacua s) :
    ∀ a ∈ baseWord X vs, a.1 ∈ (𝕋).oldLetters := by
  intro a ha
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp ha
  obtain ⟨s, hs⟩ := hv ω hω
  exact (routeExtraction X).letterOld s ω hs

/-- The product of the base states of two lists of vacua is the base state of the joined list. -/
theorem baseState_append (vs : List ℕ) (ws : List ℕ) (x y : List ℕ) (hx : x.length = vs.length) :
    baseState X (vs ++ ws) (x ++ y) = baseState X vs x * baseState X ws y := by
  induction vs generalizing x with
  | nil =>
    cases x with
    | nil => simp [baseState]
    | cons _ _ => simp at hx
  | cons ω vs ih =>
    cases x with
    | nil => simp at hx
    | cons a x =>
      simp only [List.cons_append, baseState]
      rw [ih x (by simpa using hx), mul_assoc]

/-- The word of a list of factors of the fusion is the string of base vectors of their vacua. -/
theorem vlistW_eq_baseWord (fs : List (Option ℕ)) :
    (routeExtraction X).vlistW fs = baseWord X (fs.flatMap Option.toList) := by
  induction fs with
  | nil => rfl
  | cons o fs ih =>
    rw [ReplayTable.FoldedExtraction.vlistW_cons, ih]
    cases o <;> simp [baseWord, ReplayTable.FoldedExtraction.vacW]

/-- The juxtaposed states of a list of factors of the fusion is the base state of their vacua. -/
theorem vlistS_eq_baseState : ∀ (fs : List (Option ℕ)), (∀ o ∈ fs, ∀ ω ∈ o, ∃ s, ω ∈ (𝕋).vacua s) →
    ∀ x, Valid (𝕋).alphabet.dim ((routeExtraction X).vlistW fs) x →
      (routeExtraction X).vlistS fs x = baseState X (fs.flatMap Option.toList) x
  | [], _, x, vx => by
    cases vx
    simp [ReplayTable.FoldedExtraction.vlistS, baseState]
  | o :: fs, hfs, x, vx => by
    rw [ReplayTable.FoldedExtraction.vlistW_cons] at vx
    have ih := vlistS_eq_baseState fs (fun o' ho' => hfs o' (List.mem_cons_of_mem o ho')) _ vx.drop_append
    simp only [ReplayTable.FoldedExtraction.vlistS]
    rw [ih, List.flatMap_cons]
    cases o with
    | none =>
      simp [ReplayTable.FoldedExtraction.vacS, ReplayTable.FoldedExtraction.vacW]
    | some ω =>
      obtain ⟨s, hs⟩ := hfs (some ω) List.mem_cons_self ω rfl
      obtain ⟨a, x', rfl⟩ : ∃ a x', x = a :: x' := by
        simp only [ReplayTable.FoldedExtraction.vacW, List.singleton_append] at vx
        cases vx with
        | cons _ _ => exact ⟨_, _, rfl⟩
      simp [ReplayTable.FoldedExtraction.vacS, ReplayTable.FoldedExtraction.vacW, baseState,
        (𝕋).alphabet_coupon_vacuum hs]

/-! ## Gathering four vacua into one of each side -/

/-- The scale of the normalisation of a list of factors is not zero. -/
theorem vnormScale_ne_zero (F : FuseAddrs) (ws : WordProgram) :
    ∀ fs : List (Option ℕ × Bool), (routeExtraction X).vnormScale F ws fs ≠ 0
  | [] => one_ne_zero
  | (o, s) :: fs => by
    simp only [ReplayTable.FoldedExtraction.vnormScale]
    refine mul_ne_zero ?_ (vnormScale_ne_zero F ws fs)
    have hj : ∀ ω o', (routeExtraction X).vjoinScale ω o' ≠ 0 := by
      intro ω o'
      cases o' with
      | none => exact one_ne_zero
      | some ω₂ => exact Units.ne_zero _
    cases o with
    | none => exact one_ne_zero
    | some ω =>
      cases s
      · exact mul_ne_zero ((routeExtraction X).tauScale_ne_zero _ _) (hj _ _)
      · exact hj _ _

/-- A strand passage is one of the passages of the two strands. -/
theorem mem_strandPasses (s : Bool) : ((𝕋).q, (𝕋).pass s) ∈ (𝕋).strandPasses := by
  cases s <;> simp [ReplayTable.strandPasses]

/-- **Gathering the vacua of two base-vector forms** (the two families of maps of the system in Section 14): for
vacua `N₁'`, `N₁`, `N₂'`, `N₂` (each optional) of the right, left, right and left side, there are one vacuum of each
side (each optional), a map `G` of the system from the string of their base vectors to the string of the four, and
a constant `c ≠ 0` such that `G` sends the two base vectors to `c` times the four. The right vacuum `N₂'` is carried
past `N₁` by the inverse of a transport, and two vacua of one side are split from the vacuum of their product
current by the adjoint of the product. -/
theorem exists_gather (oR₁ oL₁ oR₂ oL₂ : Option ℕ) (hR₁ : ∀ ω ∈ oR₁, ω ∈ (𝕋).vacua true)
    (hL₁ : ∀ ω ∈ oL₁, ω ∈ (𝕋).vacua false) (hR₂ : ∀ ω ∈ oR₂, ω ∈ (𝕋).vacua true)
    (hL₂ : ∀ ω ∈ oL₂, ω ∈ (𝕋).vacua false) :
    ∃ (oR oL : Option ℕ) (G : List ℕ → List ℕ → (routeLetters X).K.K) (c : (routeLetters X).K.K), c ≠ 0 ∧
      (∀ ω ∈ oR, ω ∈ (𝕋).vacua true) ∧ (∀ ω ∈ oL, ω ∈ (𝕋).vacua false) ∧
      (∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X (oR.toList ++ oL.toList))
        (baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList))) G) ∧
      ∀ u, Valid (𝕋).old.dim (baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList))) u →
        sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList)) (fun u' =>
          G u u' * baseState X (oR.toList ++ oL.toList) u') =
          c * baseState X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) u := by
  set E := routeExtraction X
  have fits := E.fuseFits_more (ws := []) (rs := []) (rows := []) (by simp) (by simp)
  set F := E.fuseAddrsOf [] E.vacLetters [] []
  set ws := [] ++ E.fuseMore [] E.vacLetters [] []
  set fs : List (Option ℕ × Bool) := [(oR₁, true), (oL₁, false), (oR₂, true), (oL₂, false)]
  have ok : ReplayTable.FoldedExtraction.FactorsOK (𝕋) fs := by
    intro p hp
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact fun ω e => hR₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₁ ω (Option.mem_def.mpr e)
    · exact fun ω e => hR₂ ω (Option.mem_def.mpr e)
    · exact fun ω e => hL₂ ω (Option.mem_def.mpr e)
  obtain ⟨G, ⟨-, natG⟩, feed⟩ := E.nfeeds_vnormE fits fs ok
  have okF := E.factorOK_vnormF fits fs ok
  set oR := (E.vnormF F ws fs).1
  set oL := (E.vnormF F ws fs).2
  have hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true := fun ω h => okF.1 ω (Option.mem_def.mp h)
  have hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false := fun ω h => okF.2 ω (Option.mem_def.mp h)
  have vacs : ∀ o ∈ ([oR, oL] : List (Option ℕ)), ∀ ω ∈ o, ∃ s, ω ∈ (𝕋).vacua s := by
    intro o ho ω hω
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact ⟨true, hR ω hω⟩
    · exact ⟨false, hL ω hω⟩
  have vacs₄ : ∀ o ∈ fs.map Prod.fst, ∀ ω ∈ o, ∃ s, ω ∈ (𝕋).vacua s := by
    intro o ho ω hω
    simp only [fs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl
    · exact ⟨true, hR₁ ω hω⟩
    · exact ⟨false, hL₁ ω hω⟩
    · exact ⟨true, hR₂ ω hω⟩
    · exact ⟨false, hL₂ ω hω⟩
  have wIn : E.vacW oR ++ E.vacW oL = baseWord X (oR.toList ++ oL.toList) := by
    have := vlistW_eq_baseWord (X := X) [oR, oL]
    simpa [ReplayTable.FoldedExtraction.vlistW] using this
  have lOut : ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) =
      (fs.map Prod.fst).flatMap Option.toList := by
    simp [fs, List.append_assoc]
  have wOut : E.vlistW (fs.map Prod.fst) =
      baseWord X ((oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) := by
    rw [vlistW_eq_baseWord, lOut]
  have lIn : oR.toList ++ oL.toList = ([oR, oL] : List (Option ℕ)).flatMap Option.toList := by simp
  have oldIn := baseWord_old (X := X) (vs := oR.toList ++ oL.toList) (by
    intro ω hω
    rcases List.mem_append.mp hω with h | h
    · exact ⟨true, hR ω (Option.mem_toList.mp h)⟩
    · exact ⟨false, hL ω (Option.mem_toList.mp h)⟩)
  have oldOut := baseWord_old (X := X) (vs := (oR₁.toList ++ oL₁.toList) ++ (oR₂.toList ++ oL₂.toList)) (by
    rw [lOut]
    intro ω hω
    obtain ⟨o, ho, hωo⟩ := List.mem_flatMap.mp hω
    exact vacs₄ o ho ω (Option.mem_toList.mp hωo))
  refine ⟨oR, oL, G, E.vnormScale F ws fs, vnormScale_ne_zero F ws fs, hR, hL, fun s => ?_, fun u vu => ?_⟩
  · have n := natG _ (mem_strandPasses s)
    rw [wIn, wOut] at n
    exact isNaturalMap_old_of_alphabet oldIn oldOut n
  · have vu' : Valid (𝕋).alphabet.dim (E.vlistW (fs.map Prod.fst)) u := by
      rw [wOut]; exact valid_alphabet_of_old oldOut vu
    have f := feed u vu'
    rw [vlistS_eq_baseState _ vacs₄ u vu', ← lOut, wIn, (𝕋).sumOver_old_dim _ oldIn] at f
    rw [← f]
    refine sumOver_congr _ _ fun u' vu'' => ?_
    have v2 : Valid (𝕋).alphabet.dim (E.vlistW [oR, oL]) u' := by
      have := valid_alphabet_of_old oldIn vu''
      rw [← wIn] at this
      simpa [ReplayTable.FoldedExtraction.vlistW] using this
    rw [vlistS_eq_baseState _ vacs u' v2, ← lIn]

/-! ## Juxtaposition -/

/-- The string of base vectors of a joined list is the joined string. -/
theorem baseWord_append (vs ws : List ℕ) : baseWord X (vs ++ ws) = baseWord X vs ++ baseWord X ws :=
  List.map_append

/-- **The juxtaposition of two base-vector forms is a base-vector form** (the paragraph "Boxes" of the proof of
Lemma 14.23): the form of the product is `(J₁ ⊗ J₂)` composed with the gathering map of `exists_gather`, divided by
its constant. -/
theorem IsBaseVectorForm.juxtapose {Y₁ Y₂ : Word} {φ₁ φ₂ : List ℕ → (routeLetters X).K.K}
    (h₁ : IsBaseVectorForm X Y₁ φ₁) (h₂ : IsBaseVectorForm X Y₂ φ₂) :
    IsBaseVectorForm X (Y₁ ++ Y₂) fun l => φ₁ (l.take Y₁.length) * φ₂ (l.drop Y₁.length) := by
  obtain ⟨oR₁, oL₁, J₁, hR₁, hL₁, nat₁, val₁⟩ := h₁
  obtain ⟨oR₂, oL₂, J₂, hR₂, hL₂, nat₂, val₂⟩ := h₂
  obtain ⟨oR, oL, G, c, hc, hR, hL, natG, feed⟩ := exists_gather oR₁ oL₁ oR₂ oL₂ hR₁ hL₁ hR₂ hL₂
  set l₁ := oR₁.toList ++ oL₁.toList
  set l₂ := oR₂.toList ++ oL₂.toList
  set B₁ := baseWord X l₁
  set B₂ := baseWord X l₂
  set J₁₂ : List ℕ → List ℕ → (routeLetters X).K.K :=
    fun o m => J₁ (o.take Y₁.length) (m.take B₁.length) * J₂ (o.drop Y₁.length) (m.drop B₁.length)
  refine ⟨oR, oL, fun o i => c⁻¹ * sumOver (𝕋).old.dim (baseWord X (l₁ ++ l₂)) (fun m => J₁₂ o m * G m i),
    hR, hL, fun s => ?_, fun l vl => ?_⟩
  · have t := isNaturalMap_tensor (nat₁ s) (nat₂ s)
    rw [← baseWord_append] at t
    exact isNaturalMap_const_mul c⁻¹ (isNaturalMap_comp (natG s) t)
  · have vy₁ := vl.take_append
    have vy₂ := vl.drop_append
    have hl : ∀ b, Valid (𝕋).old.dim (baseWord X (l₁ ++ l₂)) b →
        baseState X (l₁ ++ l₂) b = c⁻¹ * sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList)) (fun u' =>
          G b u' * baseState X (oR.toList ++ oL.toList) u') := by
      intro b vb
      rw [feed b vb, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    calc φ₁ (l.take Y₁.length) * φ₂ (l.drop Y₁.length)
        = sumOver (𝕋).old.dim B₁ (fun b₁ => sumOver (𝕋).old.dim B₂ (fun b₂ =>
            J₁₂ l (b₁ ++ b₂) * baseState X (l₁ ++ l₂) (b₁ ++ b₂))) := by
          rw [val₁ _ vy₁, val₂ _ vy₂, ← sumOver_mul_right]
          refine sumOver_congr _ _ fun b₁ vb₁ => ?_
          rw [← sumOver_mul_left]
          refine sumOver_congr _ _ fun b₂ _ => ?_
          have lb := valid_length vb₁
          have lb' : b₁.length = l₁.length := by rw [lb]; simp [B₁, baseWord]
          simp only [J₁₂, List.take_left' lb, List.drop_left' lb, baseState_append l₁ l₂ b₁ b₂ lb']
          ring
      _ = sumOver (𝕋).old.dim (baseWord X (l₁ ++ l₂)) (fun b => J₁₂ l b * baseState X (l₁ ++ l₂) b) := by
          rw [baseWord_append, sumOver_append_words]
      _ = sumOver (𝕋).old.dim (baseWord X (l₁ ++ l₂)) (fun b => J₁₂ l b * (c⁻¹ *
            sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList)) (fun u' =>
              G b u' * baseState X (oR.toList ++ oL.toList) u'))) :=
          sumOver_congr _ _ fun b vb => by rw [hl b vb]
      _ = _ := by
          simp only [← sumOver_mul_left]
          rw [sumOver_comm]
          refine sumOver_congr _ _ fun u' _ => ?_
          rw [← sumOver_mul_right]
          refine sumOver_congr _ _ fun b _ => ?_
          ring

/-- **The boxes are closed under juxtaposition** (Lemma 14.13, the operations on boxes; the paragraph "Boxes" of the
proof of Lemma 14.23): the tensor product of a box on `Y₁` and a box on `Y₂` is a box on `Y₁ Y₂`. -/
theorem IsBox.juxtapose {Y₁ Y₂ : Word} {ψ₁ ψ₂ : List ℕ → (routeLetters X).K.K} (h₁ : IsBox X Y₁ ψ₁)
    (h₂ : IsBox X Y₂ ψ₂) :
    IsBox X (Y₁ ++ Y₂) fun l => ψ₁ (l.take Y₁.length) * ψ₂ (l.drop Y₁.length) := by
  obtain ⟨fs₁, hf₁, hψ₁⟩ := h₁
  obtain ⟨fs₂, hf₂, hψ₂⟩ := h₂
  refine ⟨fs₁.flatMap fun φ₁ => fs₂.map fun φ₂ l => φ₁ (l.take Y₁.length) * φ₂ (l.drop Y₁.length), ?_,
    fun l vl => ?_⟩
  · intro φ hφ
    obtain ⟨φ₁, h1, hφ'⟩ := List.mem_flatMap.mp hφ
    obtain ⟨φ₂, h2, rfl⟩ := List.mem_map.mp hφ'
    exact (hf₁ φ₁ h1).juxtapose (hf₂ φ₂ h2)
  · show ψ₁ _ * ψ₂ _ = _
    rw [hψ₁ _ vl.take_append, hψ₂ _ vl.drop_append]
    clear hf₁ hψ₁
    induction fs₁ with
    | nil => simp
    | cons φ₁ fs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, add_mul, ih,
        List.map_map, Function.comp_def]
      congr 1
      rw [← List.sum_map_mul_left]

end Route

end SymPlGH.Paper.WireSystemRoute
