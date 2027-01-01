module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueGroups

/-!
# Class-preserving groups on product vectors

Theorem 17.23, Lemma 17.8 (line exchanges, the
collected neutral words, sorting by adjacent exchanges). The roles that only move lines (line
exchanges, line swaps, collected blocks) leave the classes of the sort letters: a run of such
groups, bare or with their readers, sends a combination of product vectors to the same combination
on the new word (`runVec_preserving_groups`, `runVec_preserving_guarded`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement
open scoped Matrix

variable {N : ℕ} {W : Type}
  {L : ExactFieldPresentation} {T : TypedRecordTables L} {ρ : CompiledRoles T N W}
  {𝕜 : Type} [CommRing 𝕜] {dim : Fin T.letters → ℕ} {n : ℕ} (cc : ClassCoords ρ (𝕜 := 𝕜) dim n)
  (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜)

omit mat in
/-- Combinations with the same functional on class lists are equal. -/
theorem vecOf_congr (w : List (CompiledLetter N)) {ι ι' : Type} [Fintype ι] [Fintype ι']
    (F : ι → 𝕜 × List (Fin n)) (F' : ι' → 𝕜 × List (Fin n))
    (h : ∀ φ : List (Fin n) → 𝕜, ∑ j, (F j).1 * φ (F j).2 = ∑ j, (F' j).1 * φ (F' j).2)
    (x : List (Fin T.letters)) : vecOf cc w F x = vecOf cc w F' x := by
  funext i
  exact h (fun c => wordVec cc w x c i)

omit mat in
/-- The vector of a product family with a unit factor. -/
theorem vecOf_prod_unit (w : List (CompiledLetter N)) {ι : Type} [Fintype ι]
    (F : ι → 𝕜 × List (Fin n)) (x : List (Fin T.letters)) :
    vecOf cc w (fun p : ι × Unit => F p.1) x = vecOf cc w F x := by
  funext i
  simp [vecOf, Fintype.sum_prod_type]

omit mat in
/-- The vector of a family indexed by `Unit` is the scaled class product vector. -/
theorem vecOf_unit (w : List (CompiledLetter N)) (a : 𝕜) (c : List (Fin n))
    (x : List (Fin T.letters)) :
    vecOf cc w (fun _ : Unit => (a, c)) x = a • wordVec cc w x c := by
  funext i
  simp [vecOf]

/-- A role leaving the classes of the sort letters. -/
def Preserving (k : CompiledRole N W) : Prop :=
  sortCount (k.output ρ.words) = sortCount k.input ∧
    ∀ cs : List (Fin n), cs.length = sortCount k.input →
      roleValue mat k *ᵥ wv cc k.input cs = wv cc (k.output ρ.words) cs

/-- **A class-preserving bare role** at a fitting position, on any combination. -/
theorem runVec_preserving_layer (w : List (CompiledLetter N)) (p : ℕ) (k : CompiledRole N W)
    (hk : Preserving cc mat k) (hfit : (⟨p, .role k⟩ : Layer N W).Fits w)
    {ι : Type} [Fintype ι] (F : ι → 𝕜 × List (Fin n)) (hF : ∀ j, (F j).2.length = sortCount w) :
    runVec mat w (vecOf cc w F (w.map ρ.letter)) [⟨p, .role k⟩] =
      some ⟨(⟨p, .role k⟩ : Layer N W).apply ρ.words w,
        vecOf cc ((⟨p, .role k⟩ : Layer N W).apply ρ.words w) F
          (((⟨p, .role k⟩ : Layer N W).apply ρ.words w).map ρ.letter)⟩ := by
  obtain ⟨l, r, hw, hl⟩ : ∃ l r, w = l ++ k.input ++ r ∧ l.length = p := by
    refine ⟨w.take p, w.drop (p + k.input.length), (Layer.split_of_fits _ w hfit).symm, ?_⟩
    have := hfit.1
    simp only [LayerOp.input] at this
    simp; omega
  subst hw; subst hl
  have happ : (⟨l.length, .role k⟩ : Layer N W).apply ρ.words (l ++ k.input ++ r) =
      l ++ k.output ρ.words ++ r := by
    simp [Layer.apply, LayerOp.input, LayerOp.output, List.drop_append]
  set q := sortCount l
  set s := sortCount k.input
  have hsplit : ∀ j, (F j).2 = (F j).2.take q ++ ((F j).2.drop q).take s ++ (F j).2.drop (q + s) := by
    intro j
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlenF : ∀ j, (F j).2.length = q + s + sortCount r := fun j => by
    rw [hF j]; simp [q, s]; omega
  have key := runVec_plain cc mat l r k (fun j => (F j).1) (fun j => (F j).2.take q)
    (fun j => ((F j).2.drop q).take s) (fun j => (F j).2.drop (q + s))
    (fun j => by simp [hlenF j, q]; omega) (fun j => by simp [hlenF j, s]; omega)
    (fun cs (_ : Unit) => ((1 : 𝕜), cs)) (fun j _ => by simp [hlenF j, hk.1, s]; omega)
    (fun j => by
      rw [hk.2 _ (by simp [hlenF j, s]; omega), vecOf_unit, one_smul])
  have hF' : (fun j => ((F j).1, (F j).2.take q ++ ((F j).2.drop q).take s ++ (F j).2.drop (q + s))) = F :=
    funext fun j => Prod.ext rfl (hsplit j).symm
  have hG' : (fun p : ι × Unit => ((F p.1).1 * (1 : 𝕜), (F p.1).2.take q ++ ((F p.1).2.drop q).take s ++
      (F p.1).2.drop (q + s))) = fun p => F p.1 :=
    funext fun p => Prod.ext (mul_one _) (hsplit p.1).symm
  simp only [hF', hG', vecOf_prod_unit] at key
  rw [happ]
  exact key

/-- **A run of class-preserving bare roles** sends a combination to the same combination on the
word it reaches. -/
theorem runVec_preserving_groups : ∀ (gs : List (Group N W))
    (w w' : List (CompiledLetter N)), (∀ g ∈ gs, ∃ p k, g = Group.plain p k ∧ Preserving cc mat k) →
    runLayers ρ.words w (gs.flatMap (Group.layers ρ.words)) = some w' →
    ∀ {ι : Type} [Fintype ι] (F : ι → 𝕜 × List (Fin n)), (∀ j, (F j).2.length = sortCount w) →
    runVec mat w (vecOf cc w F (w.map ρ.letter)) (gs.flatMap (Group.layers ρ.words)) =
      some ⟨w', vecOf cc w' F (w'.map ρ.letter)⟩
  | [], w, w', _, h, _, _, _, _ => by
    simp only [List.flatMap_nil, runLayers, Option.some.injEq] at h
    subst h; rfl
  | g :: gs, w, w', hg, h, ι, _, F, hF => by
    obtain ⟨p, k, rfl, hk⟩ := hg g List.mem_cons_self
    simp only [List.flatMap_cons, Group.layers, List.cons_append, List.nil_append] at h ⊢
    simp only [runLayers] at h
    split_ifs at h with hfit
    rw [show (⟨p, .role k⟩ : Layer N W) :: gs.flatMap (Group.layers ρ.words) =
      [⟨p, .role k⟩] ++ gs.flatMap (Group.layers ρ.words) from rfl, runVec_append,
      runVec_preserving_layer cc mat w p k hk hfit F hF, Option.bind_some]
    refine runVec_preserving_groups gs _ w' (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) h F
      (fun j => ?_)
    rw [hF j]
    have hw := Layer.split_of_fits _ w hfit
    simp only [Layer.apply, LayerOp.input, LayerOp.output] at hw ⊢
    conv_lhs => rw [← hw]
    simp only [sortCount_append, hk.1]

/-- **A run of class-preserving roles with their readers** sends a combination to the same combination on
the word it reaches. -/
theorem runVec_preserving_guarded : ∀ (gs : List (Group N W))
    (w w' : List (CompiledLetter N)), (∀ g ∈ gs, ∃ p k, g = Group.guarded p k ∧ Preserving cc mat k) →
    runLayers ρ.words w (gs.flatMap (Group.layers ρ.words)) = some w' →
    ∀ {ι : Type} [Fintype ι] (F : ι → 𝕜 × List (Fin n)), (∀ j, (F j).2.length = sortCount w) →
    runVec mat w (vecOf cc w F (w.map ρ.letter)) (gs.flatMap (Group.layers ρ.words)) =
      some ⟨w', vecOf cc w' F (w'.map ρ.letter)⟩
  | [], w, w', _, h, _, _, _, _ => by
    simp only [List.flatMap_nil, runLayers, Option.some.injEq] at h
    subst h; rfl
  | g :: gs, w, w', hg, h, ι, _, F, hF => by
    obtain ⟨p, k, rfl, hk⟩ := hg g List.mem_cons_self
    simp only [List.flatMap_cons, Group.layers, List.append_assoc, List.cons_append, List.nil_append] at h ⊢
    rw [runLayers_append] at h
    obtain ⟨wA, hA, h₁⟩ := Option.bind_eq_some_iff.mp h
    clear h
    obtain rfl := runLayers_reads_eq ρ.words _ w wA (ports_reads _ _) hA
    simp only [runLayers] at h₁
    split_ifs at h₁ with hfit
    rw [runLayers_append] at h₁
    obtain ⟨wB, hB, h₂⟩ := Option.bind_eq_some_iff.mp h₁
    clear h₁
    obtain rfl := runLayers_reads_eq ρ.words _ _ wB (ports_reads _ _) hB
    rw [runVec_append, runVec_reads cc mat F _ _ _ (ports_reads _ _) hA, Option.bind_some,
      show (⟨p, .role k⟩ : Layer N W) :: ((sortPorts (k.output ρ.words)).map
          (fun q => (⟨p + q.1, .read q.2⟩ : Layer N W)) ++ gs.flatMap (Group.layers ρ.words)) =
        [⟨p, .role k⟩] ++ ((sortPorts (k.output ρ.words)).map
          (fun q => (⟨p + q.1, .read q.2⟩ : Layer N W)) ++ gs.flatMap (Group.layers ρ.words)) from rfl,
      runVec_append, runVec_preserving_layer cc mat _ p k hk hfit F hF, Option.bind_some, runVec_append,
      runVec_reads cc mat F _ _ _ (ports_reads _ _) hB, Option.bind_some]
    refine runVec_preserving_guarded gs _ w' (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) h₂ F
      (fun j => ?_)
    rw [hF j]
    have hw := Layer.split_of_fits _ _ hfit
    simp only [Layer.apply, LayerOp.input, LayerOp.output] at hw ⊢
    conv_lhs => rw [← hw]
    simp only [sortCount_append, hk.1]

end SymPlGH.Evaluation.Ordinary.TypedRecord
