module

public import SymPlGH.Paper.Section14RecordKitBlocks

/-!
# The boxes of the kit at the matrix of the datum

A string of wire types of the kit (`Section14RecordKit.kit`) expands into a based string of letters of the table
(`expandW`), and an index of the string into an assignment of its expansion (`expandI`). The boxes of the kit are the
vectors on strings of wire types whose expansion is a realisable vector of the table, read in `ℂ`
(`Section14RecordKit.plane`). They are plane (`PlaneMaps`): zero, the number one on the empty string, the cups of the
strings, and closed under juxtaposition, rotation and closing a string against its dual (Lemma 14.13, the operations on
boxes). The expansion lemmas: `expandW_append`, `expandI_append`, `expandW_dualWord`, `expandI_dualWord`,
`expandI_injective`.

Lemma 14.13 (the boxes of the wire system), proof of Lemma 14.23.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RecordKit

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.WireSystemRoute SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Open
open SymPlGH.Decision.Even.Cert (dimsOf)
open SymPlGH.Decision.Even (PlaneMaps)
open scoped BigOperators

/-! ## Expansion of strings of wire types -/

section Expand

variable {dimE : ℕ → ℕ} {wl : ℕ → Word}

theorem expandW_append (u v : Word) : expandW wl (u ++ v) = expandW wl u ++ expandW wl v := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [expandW, ih]

theorem expandI_append : ∀ (u v : Word) (A B : List ℕ), A.length = u.length →
    expandI dimE wl (u ++ v) (A ++ B) = expandI dimE wl u A ++ expandI dimE wl v B
  | [], v, [], B, _ => by simp [expandI]
  | a :: u, v, i :: A, B, h => by
      simp only [List.cons_append, expandI]
      rw [expandI_append u v A B (by simpa using h), List.append_assoc]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem wholeWord_flip (a : Letter) : wholeWord wl (a.1, !a.2) = WordNode.dualWord (wholeWord wl a) := by
  obtain ⟨x, _ | _⟩ := a <;> simp [wholeWord, dualWord_dualWord]

theorem wholeIdx_flip (a : Letter) (i : ℕ) : wholeIdx dimE wl (a.1, !a.2) i = (wholeIdx dimE wl a i).reverse := by
  obtain ⟨x, _ | _⟩ := a <;> simp [wholeIdx]

theorem expandW_dualWord : ∀ C : Word, expandW wl (WordNode.dualWord C) = WordNode.dualWord (expandW wl C)
  | [] => rfl
  | a :: C => by
      rw [dualWord_cons, expandW_append, expandW_dualWord C]
      simp [expandW, wholeWord_flip]

theorem expandI_dualWord : ∀ (C : Word) (A : List ℕ), A.length = C.length →
    expandI dimE wl (WordNode.dualWord C) A.reverse = (expandI dimE wl C A).reverse
  | [], [], _ => rfl
  | a :: C, i :: A, h => by
      have hl : A.reverse.length = (WordNode.dualWord C).length := by
        simp only [List.length_reverse, length_dualWord]; simpa using h
      rw [dualWord_cons, List.reverse_cons, expandI_append _ _ _ _ hl, expandI_dualWord C A (by simpa using h)]
      simp [expandI, wholeIdx_flip]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem expandI_injective : ∀ {C : Word} {A A' : List ℕ}, Valid (wholeDim dimE wl) C A →
    Valid (wholeDim dimE wl) C A' → expandI dimE wl C A = expandI dimE wl C A' → A = A'
  | [], [], [], _, _, _ => rfl
  | a :: C, i :: A, i' :: A', .cons hi hA, .cons hi' hA', e => by
      simp only [expandI] at e
      obtain ⟨e₁, e₂⟩ := List.append_inj e ((length_wholeIdx a i).trans (length_wholeIdx a i').symm)
      have hii : i = i' := by
        obtain ⟨x, _ | _⟩ := a
        · simp only [wholeIdx, Bool.false_eq_true, ↓reduceIte] at e₁
          exact unflat_inj hi hi' e₁
        · simp only [wholeIdx, ↓reduceIte] at e₁
          exact unflat_inj hi hi' (List.reverse_injective e₁)
      rw [hii, expandI_injective hA hA' e₂]

theorem length_expandI_valid {C : Word} {A : List ℕ} (h : Valid (wholeDim dimE wl) C A) :
    (expandI dimE wl C A).length = (expandW wl C).length :=
  length_expandI C A (valid_length h)

theorem expandI_append_valid {u v : Word} {A : List ℕ} (h : Valid (wholeDim dimE wl) (u ++ v) A) :
    expandI dimE wl (u ++ v) A = expandI dimE wl u (A.take u.length) ++ expandI dimE wl v (A.drop u.length) := by
  conv_lhs => rw [← List.take_append_drop u.length A]
  exact expandI_append u v _ _ (valid_length h.take_append)

end Expand


/-! ## Complex multiples of plane maps -/

namespace PlaneMapsScaled

variable {dim : ℕ → ℕ} (S : PlaneMaps dim ℂ)

/-- **The complex multiples of plane maps are plane.** -/
def _root_.SymPlGH.Decision.Even.PlaneMaps.scaled : PlaneMaps dim ℂ where
  mem w t := ∃ (c : ℂ) (t₀ : List ℕ → ℂ), S.mem w t₀ ∧ ∀ l, Valid dim w l → t l = c * t₀ l
  ext := by
    rintro w t t' ⟨c, t₀, h, e⟩ e'
    exact ⟨c, t₀, h, fun l vl => (e' l vl).symm.trans (e l vl)⟩
  zero w := ⟨1, _, S.zero w, fun _ _ => by simp⟩
  unit := ⟨1, _, S.unit, fun _ _ => by simp⟩
  juxt := by
    rintro u v t s ⟨c, t₀, ht, et⟩ ⟨d, s₀, hs, es⟩
    refine ⟨c * d, _, S.juxt ht hs, fun l vl => ?_⟩
    beta_reduce
    rw [et _ vl.take_append, es _ vl.drop_append]
    ring
  rot := by
    rintro u v t ⟨c, t₀, ht, et⟩
    refine ⟨c, _, S.rot ht, fun l vl => ?_⟩
    beta_reduce
    exact et _ (List.rel_append vl.drop_append vl.take_append)
  cup Y := ⟨1, _, S.cup Y, fun _ _ => by simp⟩
  cap := by
    rintro u Y v t ⟨c, t₀, ht, et⟩
    refine ⟨c, _, S.cap ht, fun l vl => ?_⟩
    beta_reduce
    rw [← sumOver_mul_left]
    refine sumOver_congr dim Y fun a va => et _ ?_
    exact List.rel_append (List.rel_append (List.rel_append vl.take_append va) (valid_dualWord_reverse va))
      vl.drop_append

end PlaneMapsScaled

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

/-- The expansion of every string of wire types is a string of letters of the table. -/
theorem expandW_old (B : KitBlocks X) : ∀ (C : Word), ∀ a ∈ expandW B.wl C, a.1 ∈ (𝕋).oldLetters
  | [], _, h => absurd h List.not_mem_nil
  | b :: C, a, h => by
      simp only [expandW, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨c, o⟩ := b
        cases o
        · exact B.old c a h
        · obtain ⟨a', ha', e⟩ := mem_dualWord_fst h
          exact e ▸ B.old c a' ha'
      · exact expandW_old B C a h

/-- **A box of the kit** on a string of wire types: the vector is, on the indices of the string, the image in `ℂ` of a
realisable vector of the table on the expansion. -/
def planeMem (B : KitBlocks X) (Y : Word) (t : List ℕ → ℂ) : Prop :=
  ∃ ψ : List ℕ → (routeLetters X).K.K, IsRealisable X (expandW B.wl Y) ψ ∧
    ∀ A, Valid (kit B).dim Y A → t A = (routeLetters X).K.complexEmbedding (ψ (expandI (routeLetters X).dim B.wl Y A))

theorem planeMem_cast {B : KitBlocks X} {Y Y' : Word} {ψ : List ℕ → (routeLetters X).K.K}
    (h : IsRealisable X Y ψ) (e : Y = Y') : IsRealisable X Y' ψ := e ▸ h

/-- **The realisable boxes of the kit are plane** (Lemma 14.13, the operations on boxes). -/
def planeReal (B : KitBlocks X) : PlaneMaps (kit B).dim ℂ where
  mem := planeMem B
  ext := by
    rintro w t t' ⟨ψ, hψ, ht⟩ e
    exact ⟨ψ, hψ, fun A vA => (e A vA).symm.trans (ht A vA)⟩
  zero w := ⟨fun _ => 0, isRealisable_zero _, fun _ _ => (map_zero _).symm⟩
  unit := ⟨fun _ => 1, isRealisable_one, fun _ _ => (map_one _).symm⟩
  juxt := by
    rintro u v t s ⟨ψ, hψ, ht⟩ ⟨φ, hφ, hs⟩
    refine ⟨_, planeMem_cast (B := B) (IsRealisable.juxtapose (expandW_old B u) (expandW_old B v) hψ hφ)
      (expandW_append u v).symm, fun A vA => ?_⟩
    beta_reduce
    rw [expandI_append_valid vA, ht _ vA.take_append, hs _ vA.drop_append, map_mul]
    have l := length_expandI_valid (dimE := (routeLetters X).dim) (wl := B.wl) vA.take_append
    rw [List.take_left' l, List.drop_left' l]
  rot := by
    rintro u v t ⟨ψ, hψ, ht⟩
    refine ⟨_, planeMem_cast (B := B) (IsRealisable.rotate (expandW_old B u) (expandW_old B v)
      (planeMem_cast (B := B) hψ (expandW_append u v))) (expandW_append v u).symm, fun A vA => ?_⟩
    have v₁ := vA.take_append
    have v₂ := vA.drop_append
    beta_reduce
    have vr : Valid (kit B).dim (u ++ v) (A.drop v.length ++ A.take v.length) := List.rel_append v₂ v₁
    have lu : (A.drop v.length).length = u.length := valid_length v₂
    rw [ht _ vr, expandI_append_valid vA, expandI_append u v _ _ lu]
    have l := length_expandI_valid (dimE := (routeLetters X).dim) (wl := B.wl) v₁
    rw [List.take_left' l, List.drop_left' l]
  cup Y := by
    refine ⟨_, planeMem_cast (B := B) (isRealisable_cup (expandW B.wl Y) (expandW_old B Y))
      (by rw [expandW_append, expandW_dualWord]), fun A vA => ?_⟩
    have v₁ := vA.take_append
    have v₂ := vA.drop_append
    have l := length_expandI_valid (dimE := (routeLetters X).dim) (wl := B.wl) v₁
    rw [expandI_append_valid vA, List.take_left' l, List.drop_left' l]
    have hl : (A.take Y.length).length = Y.length := valid_length v₁
    have iff : A.drop Y.length = (A.take Y.length).reverse ↔
        expandI (routeLetters X).dim B.wl (WordNode.dualWord Y) (A.drop Y.length) =
          (expandI (routeLetters X).dim B.wl Y (A.take Y.length)).reverse := by
      rw [← expandI_dualWord Y _ hl]
      constructor
      · intro e; rw [e]
      · intro e
        exact expandI_injective v₂ (valid_dualWord_reverse v₁) e
    beta_reduce
    by_cases h : A.drop Y.length = (A.take Y.length).reverse
    · rw [if_pos h, if_pos (iff.1 h), map_one]
    · rw [if_neg h, if_neg (fun e => h (iff.2 e)), map_zero]
  cap := by
    rintro u Y v t ⟨ψ, hψ, ht⟩
    have eW : expandW B.wl (u ++ Y ++ WordNode.dualWord Y ++ v) =
        expandW B.wl u ++ ((expandW B.wl Y ++ WordNode.dualWord (expandW B.wl Y)) ++ expandW B.wl v) := by
      simp only [expandW_append, expandW_dualWord, List.append_assoc]
    have cl := IsRealisable.close (expandW_old B u) (expandW_old B Y) (expandW_old B v)
      (planeMem_cast (B := B) hψ eW)
    refine ⟨_, planeMem_cast (B := B) cl (expandW_append u v).symm, fun A vA => ?_⟩
    have v₁ := vA.take_append
    have v₂ := vA.drop_append
    have l := length_expandI_valid (dimE := (routeLetters X).dim) (wl := B.wl) v₁
    rw [expandI_append_valid vA, List.take_left' l, List.drop_left' l, map_sumOver]
    have term : ∀ a, Valid (kit B).dim Y a →
        t (A.take u.length ++ a ++ a.reverse ++ A.drop u.length) =
          (fun x => (routeLetters X).K.complexEmbedding (ψ (expandI (routeLetters X).dim B.wl u (A.take u.length) ++
            ((x ++ x.reverse) ++ expandI (routeLetters X).dim B.wl v (A.drop u.length)))))
            (expandI (routeLetters X).dim B.wl Y a) := by
      intro a va
      have vfull : Valid (kit B).dim (u ++ Y ++ WordNode.dualWord Y ++ v)
          (A.take u.length ++ a ++ a.reverse ++ A.drop u.length) :=
        List.rel_append (List.rel_append (List.rel_append v₁ va) (valid_dualWord_reverse va)) v₂
      rw [ht _ vfull]
      have la : a.length = Y.length := valid_length va
      have lu : (A.take u.length).length = u.length := valid_length v₁
      have e : expandI (routeLetters X).dim B.wl (u ++ Y ++ WordNode.dualWord Y ++ v)
          (A.take u.length ++ a ++ a.reverse ++ A.drop u.length) =
          expandI (routeLetters X).dim B.wl u (A.take u.length) ++
            ((expandI (routeLetters X).dim B.wl Y a ++ (expandI (routeLetters X).dim B.wl Y a).reverse) ++
              expandI (routeLetters X).dim B.wl v (A.drop u.length)) := by
        rw [expandI_append _ _ _ _ (by simp [lu, la, length_dualWord]),
          expandI_append _ _ _ _ (by simp [lu, la]), expandI_append _ _ _ _ lu,
          expandI_dualWord Y a la]
        simp only [List.append_assoc]
      rw [e]
    beta_reduce
    rw [sumOver_congr (kit B).dim Y term]
    exact sumOver_whole (M := ℂ) (dimE := (routeLetters X).dim) (wl := B.wl) Y
      (fun x => (routeLetters X).K.complexEmbedding (ψ (expandI (routeLetters X).dim B.wl u (A.take u.length) ++
        ((x ++ x.reverse) ++ expandI (routeLetters X).dim B.wl v (A.drop u.length)))))

/-- **The boxes of the kit** (Lemma 14.13): the complex multiples of the realisable boxes. They are plane. -/
def plane (B : KitBlocks X) : PlaneMaps (kit B).dim ℂ := (planeReal B).scaled

theorem plane_mem (B : KitBlocks X) (Y : Word) (t : List ℕ → ℂ) :
    (plane B).mem Y t ↔ ∃ (c : ℂ) (t₀ : List ℕ → ℂ), planeMem B Y t₀ ∧ ∀ A, Valid (kit B).dim Y A → t A = c * t₀ A :=
  Iff.rfl

end Route

end SymPlGH.Paper.Section14RecordKit
