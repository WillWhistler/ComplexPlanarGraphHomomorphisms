module

public import SymPlGH.Paper.Section14PlusC1LegExC
public import SymPlGH.Paper.Section14PlusC1ArrBnd

/-!
# The data of the legs of a key of Rule 1 from the pair indices of its legs (proof of Lemma 14.36)

The positions of the legs of a code are at most `Dn · N² + N²` when the code with its fronts shortened has at most
`Dn` items with words of at most `N` letters (`c1LegPosE_length_canon_bnd`): shortening the fronts keeps the number of
the positions of the legs. When a program prints the pair indices of the legs in their order (`τ` at the positions of
the legs) and a second one the further pair data of the name component, the data of the legs (`c1LegExCP`) lists the
kinds of the legs, the number of the legs at hidden readers and the length of the name component
(`c1LegExCP_of_pairIdx`), and the items and the last leg read at the shortened code are those read at the code with
the numbers of the front named by the label of the key at those data (`c1ItemsFC_legExCP`, `c1TailFC_legExCP`). When
the pair index of the coordinate of every leg is `τ` of its position (`plusPairIdx`), these are the numbers of the
front at the key with names `c1KeyOf` (`c1ItemsFC_legExCP_keyOf`, `c1TailFC_legExCP_keyOf`), the form of
`c1NumOfE_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

/-! ## The number of the positions of the legs -/

section Positions

variable {n : ℕ}

theorem c1IdW_length : ∀ ws : List (List (Fin n)), (idW ws).length = (ws.map List.length).sum
  | [] => rfl
  | [w] => by simp [idW]
  | w :: w' :: ws => by
      rw [idW, List.length_append, c1IdW_length (w' :: ws)]
      simp

theorem c1IdW_length_le {N : ℕ} {ws : List (List (Fin n))} (h : IdWordsBnd N ws) : (idW ws).length ≤ N * N := by
  rw [c1IdW_length]
  have hs : (ws.map List.length).sum ≤ (ws.map List.length).length * N :=
    List.sum_le_length_nsmul _ _ (fun x hx => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact h.2 w hw) |>.trans (by simp)
  rw [List.length_map] at hs
  exact hs.trans (Nat.mul_le_mul_right _ h.1)

/-- **The positions of the legs of a code of bounded items are at most `#items · N² + N²`.** -/
theorem c1LegPosE_length_le {N : ℕ} : ∀ (l : List (ArrItem n)) (t : List (List (Fin n))),
    (∀ x ∈ l, x.Bnd N) → IdWordsBnd N t → (c1LegPosE l t).length ≤ l.length * (N * N) + N * N
  | [], t, _, ht => by
      simp only [c1LegPosE, List.length_range, List.length_nil, Nat.zero_mul, Nat.zero_add]
      exact c1IdW_length_le ht
  | .hole _ _ _ _ :: l, t, hl, ht => by
      have ih := c1LegPosE_length_le l t (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ht
      simp only [c1LegPosE, List.length_map, List.length_cons]
      nlinarith
  | .leg ws w :: l, t, hl, ht => by
      have ih := c1LegPosE_length_le l t (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ht
      have hw : (idW ws).length ≤ N * N := c1IdW_length_le (hl _ List.mem_cons_self).1
      simp only [c1LegPosE, List.length_append, List.length_range, List.length_map, List.length_cons]
      nlinarith

/-- **The positions of the legs of a code whose shortened code is bounded** are at most `Dn · N² + N²`. -/
theorem c1LegPosE_length_canon_bnd {H : Type} [Group H] (σ : Fin n → H) {Dn N : ℕ} (a : ArrCode n)
    (h : ArrCode.Bnd Dn N (arrCanon σ a)) : (c1LegPosE a.1 a.2).length ≤ Dn * (N * N) + N * N := by
  rw [← c1LegPosE_canon_length σ a.1 a.2]
  have h1 := c1LegPosE_length_le (a.1.map (arrItemCanon σ)) a.2 h.1.2 h.2
  have h2 : (a.1.map (arrItemCanon σ)).length ≤ Dn := h.1.1
  exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h2) _)

end Positions

/-! ## The kinds and the counts from the pair indices -/

section PairIdx

/-- The kind of a leg is read off the pair index of its coordinate: a variable exactly at an odd pair index. -/
theorem c1LegKindV_of_pairIdx {ps wc fv : List ℕ} {m i : ℕ} (h : plusPairIdx ps wc (fv.getD m 0) = some i) :
    c1LegKindV ps fv m = (i % 2 == 1) := by
  unfold plusPairIdx at h
  by_cases hp : fv.getD m 0 ∈ ps
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), Option.some.injEq] at h
    subst h
    simp only [c1LegKindV, hp, decide_true]
    symm
    simp only [beq_iff_eq]
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)] at h
    split_ifs at h with hw
    rw [Option.some.injEq] at h
    subst h
    simp only [c1LegKindV, hp, decide_false]
    symm
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega

/-- The numbers of the even and of the odd entries of a list of numbers add up to its length. -/
theorem c1_filter_even_odd_length (l : List ℕ) :
    (l.filter fun i => i % 2 == 0).length + (l.filter fun i => i % 2 == 1).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        simp [h] <;> omega

/-- **The length of the name component of the key from the pair indices** is the number of the legs and of the
further variables. -/
theorem c1KeyT_snd_length {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q}
    {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀}
    {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
    {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
      (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
    {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
    (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
    (atoms : PlusLabKey X) (ti js₀ : List ℕ) :
    (c1KeyT X atoms ti js₀).2.length = ti.length + js₀.length := by
  have := c1_filter_even_odd_length ti
  simp only [c1KeyT, List.length_append, List.length_map]
  omega

/-- The turn indices of the legs at hidden readers are as many as the even pair indices of the legs. -/
theorem c1LegTurnIds_length_of_pairIdx (ps wc fv legPos : List ℕ) (τ : ℕ → ℕ)
    (hτ : ∀ m ∈ legPos, plusPairIdx ps wc (fv.getD m 0) = some (τ m)) :
    (c1LegTurnIds ps wc fv legPos).length = ((legPos.map τ).filter fun i => i % 2 == 0).length := by
  rw [c1LegTurnIds, List.length_map, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun m hm => ?_
  rw [c1LegKindV_of_pairIdx (hτ m hm)]
  simp only [Function.comp]
  rcases Nat.mod_two_eq_zero_or_one (τ m) with h | h <;> simp [h]

end PairIdx

/-! ## The data of the legs at the pair indices -/

section Concrete

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The multiplication lines of the expansion. -/
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
/-- The class variants. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The untyped datum of the expansion. -/
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
/-- The signature with mirrors. -/
local notation "𝐄" => (𝐔).withMirrors.signature

variable {J : Type} {eJ : BitEncoding J} (tiP js' : Program J (List ℕ) eJ (listBitEncoding NB))

/-- **The data of the legs printed from the pair indices of the legs**: at a code `a` whose legs have the pair indices
`τ` in their order, the kinds of the legs are the odd pair indices, the legs at hidden readers are the even ones, and
the length is the number of the legs and of the further entries, when these fit the bounds `Dk`, `M`. -/
theorem c1LegExCP_of_pairIdx {n : ℕ} (Dk M : ℕ) (a : ArrCode n) (τ : ℕ → ℕ) (y : J)
    (hti : tiP.run y = (c1LegPosE a.1 a.2).map τ) (hk : (c1LegPosE a.1 a.2).length ≤ Dk)
    (hl : (c1LegPosE a.1 a.2).length + (js'.run y).length ≤ M) :
    ((c1LegExCP tiP js' Dk M).run y).1.1 = (c1LegPosE a.1 a.2).map (fun m => τ m % 2 == 1) ∧
      (((c1LegExCP tiP js' Dk M).run y).2.1 : ℕ) = (((c1LegPosE a.1 a.2).map τ).filter fun i => i % 2 == 0).length ∧
      (((c1LegExCP tiP js' Dk M).run y).2.2 : ℕ) = (c1LegPosE a.1 a.2).length + (js'.run y).length := by
  have hk' : (tiP.run y).length ≤ Dk := by rw [hti, List.length_map]; exact hk
  have hl' : (tiP.run y).length + (js'.run y).length ≤ M := by rw [hti, List.length_map]; exact hl
  have hT : ((tiP.run y).filter fun i => i % 2 == 0).length ≤ M :=
    (List.length_filter_le _ _).trans (le_trans (Nat.le_add_right _ _) hl')
  obtain ⟨h1, h2, h3⟩ := c1LegExCP_run tiP js' Dk M y hk' hT hl'
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hti, List.map_map]
    rfl
  · rw [← hti]; exact h2
  · rw [h3, hti, List.length_map]

/-- The kinds printed from the pair indices are the values of any kinds of the positions that agree with the parities
of the pair indices at the positions of the legs. -/
theorem c1LegExCP_kinds_of_pairIdx {n : ℕ} (Dk M : ℕ) (a : ArrCode n) (τ : ℕ → ℕ) (y : J)
    (hti : tiP.run y = (c1LegPosE a.1 a.2).map τ) (hk : (c1LegPosE a.1 a.2).length ≤ Dk)
    (hl : (c1LegPosE a.1 a.2).length + (js'.run y).length ≤ M) (kinds : ℕ → Bool)
    (hkinds : ∀ m ∈ c1LegPosE a.1 a.2, kinds m = (τ m % 2 == 1)) :
    ((c1LegExCP tiP js' Dk M).run y).1.1 = (c1LegPosE a.1 a.2).map kinds := by
  rw [(c1LegExCP_of_pairIdx tiP js' Dk M a τ y hti hk hl).1]
  exact List.map_congr_left fun m hm => (hkinds m hm).symm

/-- **The items read at the shortened code at the data of the legs printed from the pair indices** are the items read
at the code with the numbers of the front at the length of the name component, the kinds and the number of the legs at
hidden readers. -/
theorem c1ItemsFC_legExCP (Dk M : ℕ) (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (τ : ℕ → ℕ) (y : J)
    (hti : tiP.run y = (c1LegPosE a.1 a.2).map τ) (hk : (c1LegPosE a.1 a.2).length ≤ Dk)
    (hl : (c1LegPosE a.1 a.2).length + (js'.run y).length ≤ M) (kinds : ℕ → Bool)
    (hkinds : ∀ m ∈ c1LegPosE a.1 a.2, kinds m = (τ m % 2 == 1)) (ρ : Equiv.Perm 𝐕) {r' : ℕ} (l : Fin r') :
    c1ItemsFC X r₁ r₂ a ((c1LegExCP tiP js' Dk M).run y) ρ l = c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) a.1 a.2
      (c1NumOfE X r₁ r₂ ((c1LegPosE a.1 a.2).length + (js'.run y).length) kinds (c1LegPosE a.1 a.2)
        (((c1LegPosE a.1 a.2).map τ).filter fun i => i % 2 == 0).length l) := by
  obtain ⟨-, h2, h3⟩ := c1LegExCP_of_pairIdx tiP js' Dk M a τ y hti hk hl
  rw [c1ItemsFC_eqK X r₁ r₂ a kinds _ (c1LegExCP_kinds_of_pairIdx tiP js' Dk M a τ y hti hk hl kinds hkinds) ρ l,
    h2, h3]

/-- **The last leg read at the shortened code at the data of the legs printed from the pair indices** is the last leg
read at the code with the numbers of the front at the length of the name component, the kinds and the number of the
legs at hidden readers. -/
theorem c1TailFC_legExCP (Dk M : ℕ) (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (τ : ℕ → ℕ) (y : J)
    (hti : tiP.run y = (c1LegPosE a.1 a.2).map τ) (hk : (c1LegPosE a.1 a.2).length ≤ Dk)
    (hl : (c1LegPosE a.1 a.2).length + (js'.run y).length ≤ M) (kinds : ℕ → Bool)
    (hkinds : ∀ m ∈ c1LegPosE a.1 a.2, kinds m = (τ m % 2 == 1)) (ρ : Equiv.Perm 𝐕) {r' : ℕ} (l : Fin r') :
    c1TailFC X r₁ r₂ a ((c1LegExCP tiP js' Dk M).run y) ρ l =
      c1TailE (R := plusTDatum X (routeTyping X) (concExtra X)) (S := 𝐄) a.1 a.2
        (c1NumOfE X r₁ r₂ ((c1LegPosE a.1 a.2).length + (js'.run y).length) kinds (c1LegPosE a.1 a.2)
          (((c1LegPosE a.1 a.2).map τ).filter fun i => i % 2 == 0).length l) := by
  obtain ⟨-, h2, h3⟩ := c1LegExCP_of_pairIdx tiP js' Dk M a τ y hti hk hl
  rw [c1TailFC_eqK X r₁ r₂ a kinds _ (c1LegExCP_kinds_of_pairIdx tiP js' Dk M a τ y hti hk hl kinds hkinds) ρ l,
    h2, h3]

/-- **The key with names at the pair indices printed is the key `c1KeyOf`** of the legs at the coordinates `fv`, when
the pair index of the coordinate of every leg is `τ` of its position. -/
theorem c1KeyOf_eq_printed (atoms : PlusLabKey X) (ps wc fv : List ℕ) (a : ArrCode (𝐔).letters) (τ : ℕ → ℕ) (y : J)
    (hti : tiP.run y = (c1LegPosE a.1 a.2).map τ)
    (hτ : ∀ m ∈ c1LegPosE a.1 a.2, plusPairIdx ps wc (fv.getD m 0) = some (τ m)) :
    c1KeyOf X atoms ps wc fv (c1LegPosE a.1 a.2) [] (js'.run y) = c1KeyT X atoms (tiP.run y) (js'.run y) := by
  rw [hti]
  exact c1KeyOf_eq_c1KeyT X atoms ps wc fv _ _ τ hτ

/-- **The items read at the shortened code at the data of the legs printed from the pair indices are the items read at
the code with the numbers of the front named by the label of the key `c1KeyOf`** (the right side of `c1NumOfE_eq`, at
no further turn indices), when the pair index of the coordinate of every leg is `τ` of its position. -/
theorem c1ItemsFC_legExCP_keyOf (Dk M : ℕ) (r₁ r₂ : ℕ) (atoms : PlusLabKey X) (ps wc fv : List ℕ)
    (a : ArrCode (𝐔).letters) (τ : ℕ → ℕ) (y : J)
    (hti : tiP.run y = (c1LegPosE a.1 a.2).map τ)
    (hτ : ∀ m ∈ c1LegPosE a.1 a.2, plusPairIdx ps wc (fv.getD m 0) = some (τ m))
    (hk : (c1LegPosE a.1 a.2).length ≤ Dk) (hl : (c1LegPosE a.1 a.2).length + (js'.run y).length ≤ M)
    (ρ : Equiv.Perm 𝐕) {r' : ℕ} (l : Fin r') :
    c1ItemsFC X r₁ r₂ a ((c1LegExCP tiP js' Dk M).run y) ρ l = c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) a.1 a.2
      (c1NumOfE X r₁ r₂ (c1KeyOf X atoms ps wc fv (c1LegPosE a.1 a.2) [] (js'.run y)).2.length (c1LegKindV ps fv)
        (c1LegPosE a.1 a.2) (c1LegTurnIds ps wc fv (c1LegPosE a.1 a.2) ++ []).length l) := by
  rw [c1ItemsFC_legExCP X tiP js' Dk M r₁ r₂ a τ y hti hk hl (c1LegKindV ps fv)
    (fun m hm => c1LegKindV_of_pairIdx (hτ m hm)) ρ l, c1KeyOf_eq_printed X tiP js' atoms ps wc fv a τ y hti hτ,
    c1KeyT_snd_length, hti, List.length_map, List.append_nil, c1LegTurnIds_length_of_pairIdx ps wc fv _ τ hτ]

/-- **The last leg read at the shortened code at the data of the legs printed from the pair indices is the last leg
read at the code with the numbers of the front named by the label of the key `c1KeyOf`**, when the pair index of the
coordinate of every leg is `τ` of its position. -/
theorem c1TailFC_legExCP_keyOf (Dk M : ℕ) (r₁ r₂ : ℕ) (atoms : PlusLabKey X) (ps wc fv : List ℕ)
    (a : ArrCode (𝐔).letters) (τ : ℕ → ℕ) (y : J)
    (hti : tiP.run y = (c1LegPosE a.1 a.2).map τ)
    (hτ : ∀ m ∈ c1LegPosE a.1 a.2, plusPairIdx ps wc (fv.getD m 0) = some (τ m))
    (hk : (c1LegPosE a.1 a.2).length ≤ Dk) (hl : (c1LegPosE a.1 a.2).length + (js'.run y).length ≤ M)
    (ρ : Equiv.Perm 𝐕) {r' : ℕ} (l : Fin r') :
    c1TailFC X r₁ r₂ a ((c1LegExCP tiP js' Dk M).run y) ρ l =
      c1TailE (R := plusTDatum X (routeTyping X) (concExtra X)) (S := 𝐄) a.1 a.2
        (c1NumOfE X r₁ r₂ (c1KeyOf X atoms ps wc fv (c1LegPosE a.1 a.2) [] (js'.run y)).2.length (c1LegKindV ps fv)
          (c1LegPosE a.1 a.2) (c1LegTurnIds ps wc fv (c1LegPosE a.1 a.2) ++ []).length l) := by
  rw [c1TailFC_legExCP X tiP js' Dk M r₁ r₂ a τ y hti hk hl (c1LegKindV ps fv)
    (fun m hm => c1LegKindV_of_pairIdx (hτ m hm)) ρ l, c1KeyOf_eq_printed X tiP js' atoms ps wc fv a τ y hti hτ,
    c1KeyT_snd_length, hti, List.length_map, List.append_nil, c1LegTurnIds_length_of_pairIdx ps wc fv _ τ hτ]

end Concrete

end SymPlGH.Paper.Section14Record
