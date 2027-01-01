module

public import SymPlGH.Paper.WireSystemRouteLaws
public import SymPlGH.Paper.WireSystemBentMaps

/-!
# Base-vector forms and boxes at the wire system of the matrix of the datum

At the wire system that finite type provides at the matrix of the datum (the replay table of the route), a
*base-vector form* on a string `Y` is a vector `J(β_{N'} ⊗ β_N)`: the vacua of at most one current of the bank of
the right side and of at most one of the left side, in this order, fed to a map `J` into `Y` that commutes with the
passages of both colours (`IsBaseVectorForm`). The *boxes* are the finite sums of base-vector forms (`IsBox`), so
that law (B4) of Lemma 14.13 holds by definition (`IsBox.exists_forms`). The other laws on boxes hold:

* the number `1`, the zero vector and the cup of every string of wires are boxes (`isBox_one`, `isBox_zero`,
  `isBox_cup`);
* (B3) every base vector is a box (`isBox_baseVector`);
* (B5) the emitted vectors of a base-vector form are boxes: the vacuum of the left side removed and its leg bent to
  the end of the string by the cup of its wire (`isBox_emitted`), and with the sides exchanged, the leg of the right
  side bent to the front (`isBox_emittedRight`);
* (B6) the value of every closed tree is a box (`isBox_closedTree`).

`wireSystem_laws` bundles them, with the readout law (B2) and the finiteness of the lines of the Gram matrices of
the closed trees, at every even datum of finite raw type.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.WireSystemRoute

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle

/-- A map that commutes with the passages, times a constant. -/
theorem isNaturalMap_const_mul {K : Type} [CommRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} {X Y : Word}
    {f : List ℕ → List ℕ → K} (c : K) (nat : IsNaturalMap dim n h X Y f) :
    IsNaturalMap dim n h X Y (fun y x => c * f y x) := by
  intro i j hi hj y' x vy vx
  have e := nat i j hi hj y' x vy vx
  calc _ = c * sumOver dim Y (fun y => wordBlock n h Y j i y' y * f y x) := by
        rw [← sumOver_mul_left dim]
        exact sumOver_congr dim Y fun y _ => by ring
    _ = c * sumOver dim X (fun x' => f y' x' * wordBlock n h X j i x' x) := by rw [e]
    _ = _ := by
        rw [← sumOver_mul_left dim]
        exact sumOver_congr dim X fun x' _ => by ring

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
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)]
    [DecidableEq (ClassVariant D DL DR C)]

/-- The replay table of the route at its typing. -/
local notation "𝕋" => routeTable X (routeTyping X)

/-- The string of the base vectors of a list of vacua: the dual of the current of each. -/
def baseWord (vs : List ℕ) : Word := vs.map fun ω => ((routeExtraction X).vacLetter ω, true)

/-- The tensor product of the base vectors of a list of vacua, at an index list of their string. -/
def baseState : List ℕ → List ℕ → (routeLetters X).K.K
  | [], _ => 1
  | ω :: vs, a :: b => (𝕋).old.coupon ω [] [((routeExtraction X).vacLetter ω, true)] [a] [] * baseState vs b
  | _ :: _, [] => 0

/-- **A base-vector form** on the string `Y`: a vector `J(β_{N'} ⊗ β_N)`, for a vacuum of at most one current of
the bank of the right side and of at most one of the left side, in this order, and a map `J` from their string
into `Y` that commutes with the passages of both colours. -/
def IsBaseVectorForm (Y : Word) (ψ : List ℕ → (routeLetters X).K.K) : Prop :=
  ∃ (oR oL : Option ℕ) (J : List ℕ → List ℕ → (routeLetters X).K.K),
    (∀ ω ∈ oR, ω ∈ (𝕋).vacua true) ∧ (∀ ω ∈ oL, ω ∈ (𝕋).vacua false) ∧
    (∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X (oR.toList ++ oL.toList)) Y J) ∧
    ∀ y, Valid (𝕋).old.dim Y y →
      ψ y = sumOver (𝕋).old.dim (baseWord X (oR.toList ++ oL.toList))
        (fun b => J y b * baseState X (oR.toList ++ oL.toList) b)

/-- **The boxes of the system** at the matrix of the datum: the finite sums of base-vector forms on a string. -/
def IsBox (Y : Word) (ψ : List ℕ → (routeLetters X).K.K) : Prop :=
  ∃ forms : List (List ℕ → (routeLetters X).K.K), (∀ φ ∈ forms, IsBaseVectorForm X Y φ) ∧
    ∀ y, Valid (𝕋).old.dim Y y → ψ y = (forms.map fun φ => φ y).sum

variable {X}

/-- **Every box is a finite sum of base-vector forms** (law (B4) of Lemma 14.13). -/
theorem IsBox.exists_forms {Y : Word} {ψ : List ℕ → (routeLetters X).K.K} (h : IsBox X Y ψ) :
    ∃ forms : List (List ℕ → (routeLetters X).K.K), (∀ φ ∈ forms, IsBaseVectorForm X Y φ) ∧
      ∀ y, Valid (𝕋).old.dim Y y → ψ y = (forms.map fun φ => φ y).sum := h

/-- A base-vector form is a box. -/
theorem IsBaseVectorForm.is_box {Y : Word} {ψ : List ℕ → (routeLetters X).K.K} (h : IsBaseVectorForm X Y ψ) :
    IsBox X Y ψ :=
  ⟨[ψ], fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact h, fun y _ => by simp⟩

/-- **The zero vector is a box.** -/
theorem isBox_zero (Y : Word) : IsBox X Y fun _ => 0 := ⟨[], fun _ h => by simp at h, fun _ _ => by simp⟩

/-- **The number `1` on the empty string is a box.** -/
theorem isBox_one : IsBox X [] fun _ => 1 := by
  refine IsBaseVectorForm.is_box ⟨none, none, fun o i => if o = i then 1 else 0, by simp, by simp,
    fun s => isNaturalMap_identity _, fun y vy => ?_⟩
  cases vy
  simp [baseWord, baseState, sumOver]

/-- **The cup of every string of wires is a box**: on `Y Y^∨`, the vector reading `1` exactly at the index lists
`y y^r`. -/
theorem isBox_cup (W : RouteWireSystem X) (Y : Word) (hY : ∀ a ∈ Y, a.1 ∈ (𝕋).oldLetters) :
    IsBox X (Y ++ WordNode.dualWord Y)
      fun l => if l.drop Y.length = (l.take Y.length).reverse then 1 else 0 := by
  refine IsBaseVectorForm.is_box ⟨none, none,
    fun l u => if l.take Y.length = (u ++ (l.drop Y.length).reverse) then 1 else 0, by simp, by simp,
    fun s => ?_, fun l vl => ?_⟩
  · have nat := isNaturalMap_bendLast (W.magic s) (fun x hx => W.mate s x hx) [] Y Y hY
      (fun o i => if o = i then 1 else 0) (isNaturalMap_identity Y)
    simpa [baseWord] using nat
  · obtain ⟨y, w, rfl, vy, vw⟩ := valid_append_iff.mp vl
    have ly := valid_length vy
    simp only [baseWord, Option.toList_none, List.append_nil, List.map_nil, sumOver, baseState, mul_one,
      List.nil_append, List.take_left' ly, List.drop_left' ly]
    by_cases e : w = y.reverse
    · subst e; simp
    · have e' : y ≠ w.reverse := fun h => e (by rw [h, List.reverse_reverse])
      simp [e, e']

/-- **Every base vector is a box** (law (B3) of Lemma 14.13): the vacuum of a current of the bank of either side,
on the dual of its current. -/
theorem isBox_baseVector (s : Bool) {ω : ℕ} (hω : ω ∈ (𝕋).vacua s) :
    IsBox X [((routeExtraction X).vacLetter ω, true)]
      fun y => (𝕋).old.coupon ω [] [((routeExtraction X).vacLetter ω, true)] y [] := by
  have key : ∀ y, Valid (𝕋).old.dim [((routeExtraction X).vacLetter ω, true)] y →
      (𝕋).old.coupon ω [] [((routeExtraction X).vacLetter ω, true)] y [] =
        sumOver (𝕋).old.dim (baseWord X [ω]) (fun b => (if y = b then 1 else 0) * baseState X [ω] b) := by
    intro y vy
    rw [show baseWord X [ω] = [((routeExtraction X).vacLetter ω, true)] from rfl,
      MagicBlocks.sumOver_delta _ _ y vy]
    obtain ⟨a, -, rfl⟩ := singleton_valid_iff.mp vy
    simp [baseState]
  cases s
  · exact IsBaseVectorForm.is_box ⟨none, some ω, fun o i => if o = i then 1 else 0, by simp,
      fun ω' h => Option.mem_some_iff.mp h ▸ hω, fun _ => isNaturalMap_identity _,
      fun y vy => key y vy⟩
  · exact IsBaseVectorForm.is_box ⟨some ω, none, fun o i => if o = i then 1 else 0,
      fun ω' h => Option.mem_some_iff.mp h ▸ hω, by simp, fun _ => isNaturalMap_identity _,
      fun y vy => key y vy⟩

/-- **The emitted vectors of a base-vector form are boxes** (law (B5) of Lemma 14.13): for a base-vector form
`J(β_{N'} ⊗ β_N)` on `Y` whose left vacuum `ω` is present and every constant `c`, the vector
`c (J(β_{N'} ⊗ ·) ⊗ 1_{N^∨})(cup of N)` on `Y N^∨` is a box. -/
theorem isBox_emitted (W : RouteWireSystem X) {Y : Word} (oR : Option ℕ) (hR : ∀ ω ∈ oR, ω ∈ (𝕋).vacua true)
    {ω : ℕ} (hω : ω ∈ (𝕋).vacua false) (J : List ℕ → List ℕ → (routeLetters X).K.K)
    (nat : ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X (oR.toList ++ [ω])) Y J)
    (c : (routeLetters X).K.K) :
    IsBox X (Y ++ WordNode.dualWord [((routeExtraction X).vacLetter ω, true)])
      fun l => c * sumOver (𝕋).old.dim (baseWord X oR.toList) (fun b =>
        J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState X oR.toList b) := by
  have hV : MagicBlocks.OnWord (𝕋).oldLetters [((routeExtraction X).vacLetter ω, true)] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact (routeExtraction X).letterOld false ω hω
  refine IsBaseVectorForm.is_box ⟨oR, none,
    fun l u => c * J (l.take Y.length) (u ++ (l.drop Y.length).reverse), hR, by simp, fun s => ?_,
    fun l _ => ?_⟩
  · have hw : baseWord X (oR.toList ++ [ω]) = baseWord X oR.toList ++ [((routeExtraction X).vacLetter ω, true)] :=
      List.map_append
    have b := isNaturalMap_bendLast (W.magic s) (fun x hx => W.mate s x hx) (baseWord X oR.toList)
      [((routeExtraction X).vacLetter ω, true)] Y hV J (hw ▸ nat s)
    simpa using isNaturalMap_const_mul c b
  · simp only [Option.toList_none, List.append_nil]
    rw [← sumOver_mul_left]
    exact sumOver_congr _ _ fun b _ => by ring

/-- **The emitted vectors with the sides exchanged are boxes** (law (B5) of Lemma 14.13): for a base-vector form
`J(β_{N'} ⊗ β_N)` on `Y` whose right vacuum `ω` is present and every constant `c`, the vector
`c (1_{N'^∨} ⊗ J(· ⊗ β_N))(cup of N')` on `N'^∨ Y` is a box. -/
theorem isBox_emittedRight (W : RouteWireSystem X) {Y : Word} {ω : ℕ} (hω : ω ∈ (𝕋).vacua true)
    (oL : Option ℕ) (hL : ∀ ω ∈ oL, ω ∈ (𝕋).vacua false) (J : List ℕ → List ℕ → (routeLetters X).K.K)
    (nat : ∀ s, IsNaturalMap (𝕋).old.dim (𝕋).q ((𝕋).pass s) (baseWord X ([ω] ++ oL.toList)) Y J)
    (c : (routeLetters X).K.K) :
    IsBox X (WordNode.dualWord [((routeExtraction X).vacLetter ω, true)] ++ Y)
      fun l => c * sumOver (𝕋).old.dim (baseWord X oL.toList) (fun b =>
        J (l.drop 1) ((l.take 1).reverse ++ b) * baseState X oL.toList b) := by
  have hU : MagicBlocks.OnWord (𝕋).oldLetters [((routeExtraction X).vacLetter ω, true)] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact (routeExtraction X).letterOld true ω hω
  refine IsBaseVectorForm.is_box ⟨none, oL,
    fun l v => c * J (l.drop 1) ((l.take 1).reverse ++ v), by simp, hL, fun s => ?_, fun l _ => ?_⟩
  · have hw : baseWord X ([ω] ++ oL.toList) = [((routeExtraction X).vacLetter ω, true)] ++ baseWord X oL.toList :=
      List.map_append
    have b := isNaturalMap_bendFirst (W.magic s) (fun x hx => W.mate s x hx)
      [((routeExtraction X).vacLetter ω, true)] (baseWord X oL.toList) Y hU J (hw ▸ nat s)
    simpa using isNaturalMap_const_mul c b
  · simp only [Option.toList_none, List.nil_append]
    rw [← sumOver_mul_left]
    exact sumOver_congr _ _ fun b _ => by ring

/-- **The value of every closed tree is a box** (law (B6) of Lemma 14.13): the value of a well placed pure closed
root tree of either side, whose decoder inputs are based at the source one, on its contour word. -/
theorem isBox_closedTree (W : RouteWireSystem X) (word : ℕ → Word) (t : RootTree) (good : t.Good (𝕋) word)
    (inputsBased : ∀ g ∈ t.grafts, PathChain (𝕋).letterPath 1 (word g.input)) :
    IsBox X (t.portWord word) (t.state (𝕋) word) := by
  obtain ⟨ω, hω, J, nat, val⟩ := W.closedTree_baseVectorForm word t good inputsBased
  have key : ∀ y, Valid (𝕋).old.dim (t.portWord word) y →
      t.state (𝕋) word y = sumOver (𝕋).old.dim (baseWord X [ω]) (fun b => J y b * baseState X [ω] b) := by
    intro y vy
    rw [← val y vy]
    show _ = ∑ a : Fin _, _
    exact Finset.sum_congr rfl fun a _ => by simp [baseState, sumOver, mul_comm]
  cases hs : t.shore
  · rw [hs] at hω
    exact IsBaseVectorForm.is_box ⟨none, some ω, J, by simp,
      fun ω' h => Option.mem_some_iff.mp h ▸ hω, nat, key⟩
  · rw [hs] at hω
    exact IsBaseVectorForm.is_box ⟨some ω, none, J,
      fun ω' h => Option.mem_some_iff.mp h ▸ hω, by simp, nat, key⟩

end Route

/-- **Finite type provides a wire system with base vectors at the matrix of the datum, with its laws**
(Lemma 14.13 at the matrix of the datum). For an even datum `D` with a framed cyclic presentation `Cy` of finite raw
type, the replay table of the route at the replica of order one of `D` at roots is a wire system with base vectors
(`RouteWireSystem`: the laws (W1) to (W4) and (B1)) whose Hadamard matrix is the block of `D`, read through the root
coefficients and the embedding of the field of the replica into the field of the letters, and:

* (B2) at every vacuum of a bank, the diagonal blocks of the passage through the dual of its current send the vacuum
  to a nonzero constant times a listed readout of that side;
* the number `1`, the cups of the strings of wires, the base vectors (B3), the emitted vectors of the base-vector
  forms (B5) and the values of the closed trees (B6) are boxes, and every box is a finite sum of base-vector forms
  (B4) by definition (`IsBox`);
* the Gram matrices of the closed trees of each side lie on finitely many lines. -/
theorem wireSystem_laws {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
    {D : FramedProductData P₀ R₀} {n : ℕ}
    (Cy : FramedCyclicPresentation D n) (even : FramedCyclicPresentation.IsEvenDatum D n)
    (raw : Cy.HasFiniteRawType) :
    ∃ E : EvenRouteEntrance (D.replica 1 (Cy.rootCoefficients 1)) (Cy.replicaAtRoots 1),
      letI := E.nonempty
      ∃ _ : RouteWireSystem E.X,
        (∀ a b : Fin q, (routeTable E.X (routeTyping E.X)).H (Fin.cast (pow_one q).symm a)
          (Fin.cast (pow_one q).symm b) = (routeLetters E.X).ι
            (Cy.rootCoefficients 1 (D.presentation.block a b))) ∧
        -- (B2)
        (∀ s, ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua s,
          ∃ k ∈ (routeTable E.X (routeTyping E.X)).decoders s, ∃ c : (routeLetters E.X).K.K, c ≠ 0 ∧
            ∀ x, x < (routeTable E.X (routeTyping E.X)).q →
              ∀ a', a' < (routeTable E.X (routeTyping E.X)).old.dim ((routeExtraction E.X).vacLetter ω) →
                ∑ a : Fin ((routeTable E.X (routeTyping E.X)).old.dim ((routeExtraction E.X).vacLetter ω)),
                    (routeTable E.X (routeTyping E.X)).pass s ((routeExtraction E.X).vacLetter ω, true)
                        x x a' a.val *
                      (routeTable E.X (routeTyping E.X)).old.coupon ω []
                        [((routeExtraction E.X).vacLetter ω, true)] [a.val] [] =
                  c * (routeTable E.X (routeTyping E.X)).old.coupon k []
                    [((routeExtraction E.X).vacLetter ω, true),
                      ((if s then (routeTable E.X (routeTyping E.X)).L.strandR
                        else (routeTable E.X (routeTyping E.X)).L.strandL), false)] [a', x] []) ∧
        -- the unit and the cups
        IsBox E.X [] (fun _ => 1) ∧
        (∀ Y : Word, (∀ a ∈ Y, a.1 ∈ (routeTable E.X (routeTyping E.X)).oldLetters) →
          IsBox E.X (Y ++ WordNode.dualWord Y)
            fun l => if l.drop Y.length = (l.take Y.length).reverse then 1 else 0) ∧
        -- (B3)
        (∀ s, ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua s,
          IsBox E.X [((routeExtraction E.X).vacLetter ω, true)]
            fun y => (routeTable E.X (routeTyping E.X)).old.coupon ω []
              [((routeExtraction E.X).vacLetter ω, true)] y []) ∧
        -- (B5)
        (∀ (Y : Word) (oR : Option ℕ), (∀ ω ∈ oR, ω ∈ (routeTable E.X (routeTyping E.X)).vacua true) →
          ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua false, ∀ J : List ℕ → List ℕ → (routeLetters E.X).K.K,
          (∀ s, IsNaturalMap (routeTable E.X (routeTyping E.X)).old.dim (routeTable E.X (routeTyping E.X)).q
            ((routeTable E.X (routeTyping E.X)).pass s) (baseWord E.X (oR.toList ++ [ω])) Y J) →
          ∀ c : (routeLetters E.X).K.K,
            IsBox E.X (Y ++ WordNode.dualWord [((routeExtraction E.X).vacLetter ω, true)])
              fun l => c * sumOver (routeTable E.X (routeTyping E.X)).old.dim (baseWord E.X oR.toList) (fun b =>
                J (l.take Y.length) (b ++ (l.drop Y.length).reverse) * baseState E.X oR.toList b)) ∧
        (∀ (Y : Word), ∀ ω ∈ (routeTable E.X (routeTyping E.X)).vacua true, ∀ (oL : Option ℕ),
          (∀ ω ∈ oL, ω ∈ (routeTable E.X (routeTyping E.X)).vacua false) →
          ∀ J : List ℕ → List ℕ → (routeLetters E.X).K.K,
          (∀ s, IsNaturalMap (routeTable E.X (routeTyping E.X)).old.dim (routeTable E.X (routeTyping E.X)).q
            ((routeTable E.X (routeTyping E.X)).pass s) (baseWord E.X ([ω] ++ oL.toList)) Y J) →
          ∀ c : (routeLetters E.X).K.K,
            IsBox E.X (WordNode.dualWord [((routeExtraction E.X).vacLetter ω, true)] ++ Y)
              fun l => c * sumOver (routeTable E.X (routeTyping E.X)).old.dim (baseWord E.X oL.toList) (fun b =>
                J (l.drop 1) ((l.take 1).reverse ++ b) * baseState E.X oL.toList b)) ∧
        -- (B6)
        (∀ (word : ℕ → Word) (t : RootTree), t.Good (routeTable E.X (routeTyping E.X)) word →
          (∀ g ∈ t.grafts, PathChain (routeTable E.X (routeTyping E.X)).letterPath 1 (word g.input)) →
          IsBox E.X (t.portWord word) (t.state (routeTable E.X (routeTyping E.X)) word)) ∧
        -- the lines of the Gram matrices of the closed trees
        ∀ [DecidableEq (routeLetters E.X).K.K] (s : Bool),
          {ρ | ∃ (word : ℕ → Word) (t : RootTree), t.shore = s ∧
            t.Good (routeTable E.X (routeTyping E.X)) word ∧
            rayOf (t.gram (routeTable E.X (routeTyping E.X)) word) = ρ}.Finite := by
  obtain ⟨E, ⟨W⟩, hH⟩ := exists_routeWireSystem_of_finiteRawType Cy even raw
  let _ : Nonempty (Fin (q ^ 1)) := E.nonempty
  exact ⟨E, W, hH, fun s ω hω => RouteWireSystem.baseVector_readout s hω, isBox_one,
    fun Y hY => isBox_cup W Y hY, fun s ω hω => isBox_baseVector s hω,
    fun Y oR hR ω hω J nat c => isBox_emitted W oR hR hω J nat c,
    fun Y ω hω oL hL J nat c => isBox_emittedRight W hω oL hL J nat c,
    fun word t good based => isBox_closedTree W word t good based,
    fun s => W.closedTree_gram_lines_finite s⟩

end SymPlGH.Paper.WireSystemRoute
