module

public import SymPlGH.Decision.Loops.Cut.Exchange

/-!
# Inserting and deleting loops at a cut (Section 44)

Section 44: the first step is realized by an embedding into a sum of paths with the new string. To insert `r`
at a cut with simple unit `a`, take a chain path `B` from `b` to `a` of length at most `k - 1` and insert
`B Z_r Bᵛ` by the cup of `B` and the inclusion of `b` into `Z_r`. To delete an occurrence take the subpath `H`
realizing its letters, including the chain factors between them, and at its right end `a` choose `B` as above;
then `H ↪ H B Z_rᵛ Bᵛ`.

A token word that does not fit is a zero object and embeds everywhere. In a fitting word the letters fix the
vertex of the loop graph at every cut (`CutSetting.vertex`): an inserted relator, and a deleted one, is a loop at
the class of the simple unit of its cut (`loop_ins`, `loop_del`). The witness of the relator (for a deletion,
the dual of the witness of its inverse) sits at a unit of that class, which a bridge joins to the cut; the cup of
the bridge followed by the inclusion of the unit into the witness, placed at the cut, is the required isometry
(`insert_witness`, with `joinIso`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Vertices of inserted and deleted loops -/

section Graph

variable {g : LoopGraph}

/-- A nonempty word is a path from one vertex only. -/
theorem path_start {s t s' t' : Fin g.nv} {w : List g.Letter} (h : g.Path s t w) (h' : g.Path s' t' w)
    (hw : w ≠ []) : s = s' := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a w => exact h.1.symm.trans h'.1

/-- Two paths with the same end vertex and word, both from `y` or both nonempty, start at the same vertex. -/
theorem path_start' {y y' t : Fin g.nv} {q : List g.Letter} (h : g.Path y t q) (h' : g.Path y' t q) : y = y' := by
  cases q with
  | nil =>
    have e1 : y = t := h
    have e2 : y' = t := h'
    rw [e1, e2]
  | cons a q => exact path_start h h' (List.cons_ne_nil _ _)

/-- **An inserted loop sits at the vertex of its cut.** -/
theorem loop_ins {s t x y z : Fin g.nv} {p q r : List g.Letter} (hp : g.Path x y p) (hq : g.Path y z q)
    (hne : p ++ q ≠ []) (h1 : g.Path s t (p ++ q)) (h2 : g.Path s t (p ++ r ++ q)) : g.Path y y r := by
  obtain ⟨m, hm1, hm2⟩ := LoopGraph.Path.split h1
  obtain ⟨m', hm1', hm2'⟩ := LoopGraph.Path.split h2
  obtain ⟨n, hn1, hn2⟩ := LoopGraph.Path.split hm1'
  have hnm : n = m := LoopGraph.Path.unique hn1 hm1
  have hmy : m = y := by
    by_cases hp0 : p = []
    · subst hp0
      have hsm : s = m := hm1
      have hxy : x = y := hp
      have hq0 : q ≠ [] := by simpa using hne
      rw [← hsm]
      exact path_start (by rw [hsm]; exact hm2) hq hq0
    · have hsx : s = x := path_start hm1 hp hp0
      subst hsx
      exact LoopGraph.Path.unique hm1 hp
  have hm'm : m' = m := path_start' hm2' hm2
  rw [hnm, hmy] at hn2
  rw [hm'm, hmy] at hn2
  exact hn2

/-- **A deleted loop sits at the vertex of its cut.** -/
theorem loop_del {s t x y : Fin g.nv} {p q r : List g.Letter} (hr : g.Path x y r) (hr0 : r ≠ [])
    (h1 : g.Path s t (p ++ r ++ q)) (h2 : g.Path s t (p ++ q)) : g.Path y y r := by
  obtain ⟨m, hm1, hm2⟩ := LoopGraph.Path.split h1
  obtain ⟨n, hn1, hn2⟩ := LoopGraph.Path.split hm1
  obtain ⟨n', hn1', hn2'⟩ := LoopGraph.Path.split h2
  have hnx : n = x := path_start hn2 hr hr0
  have hmy : m = y := by rw [hnx] at hn2; exact LoopGraph.Path.unique hn2 hr
  have hnn : n' = n := LoopGraph.Path.unique hn1' hn1
  have hxy : n' = m := path_start' hn2' hm2
  rw [hnn, hnx, hmy] at hxy
  rw [hxy] at hr
  exact hr

end Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph}

namespace CutSetting

variable {S : CutSetting g d} {k ℓ : ℕ}

/-- **Inserting a witness at a join** whose simple unit is `a`: the cup of a bridge `B` from `a` to `b`, then the
inclusion of `b` into the witness `Z`. -/
theorem insert_witness {A Q : TargetRanges d} {a b : Fin S.m}
    (hj : ract (unitK d (S.o a)) A = 𝟙 A ∨ lact (unitK d (S.o a)) Q = 𝟙 Q) (B Z : List (Tok S.m S.Γ))
    {cup : unitObj (S.o_proj a) ⟶ S.path B ⊗ (unitObj (S.o_proj b) ⊗ S.path (dualW Tok.dual B))}
    (hcup : IsIsometry (DaggerKaroubi.monoidalDagger d) cup) {i : unitObj (S.o_proj b) ⟶ S.path Z}
    (hi : IsIsometry (DaggerKaroubi.monoidalDagger d) i) :
    ∃ e : A ⊗ Q ⟶ A ⊗ ((S.path B ⊗ (S.path Z ⊗ S.path (dualW Tok.dual B))) ⊗ Q),
      IsIsometry (DaggerKaroubi.monoidalDagger d) e := by
  have hj' : IsIsometry (DaggerKaroubi.monoidalDagger d) (cup ≫ S.path B ◁ (i ▷ S.path (dualW Tok.dual B))) :=
    by isom
  exact ⟨_, joinIso (S.o_proj a) hj hj'⟩

/-- The relators are closed under inversion, free pairs too. -/
theorem inv_mem {r : List g.Letter} (F : CutFacts S k ℓ) (hr : r ∈ g.rels ∨ ∃ a, r = [a, g.inv1 a]) :
    g.inv r ∈ g.rels ∨ ∃ a, g.inv r = [a, g.inv1 a] := by
  rcases hr with hr | ⟨a, rfl⟩
  · exact Or.inl (F.rels_inv _ hr)
  · refine Or.inr ⟨a, ?_⟩
    rw [LoopGraph.inv_cons, LoopGraph.inv_cons, LoopGraph.inv_nil, LoopGraph.inv1_inv1]
    rfl

/-- **Insertion** (for the neutral bound). -/
theorem ins_tok (F : CutFacts S k ℓ) (s t : Fin g.nv) (P Q : List (Tok S.m S.Γ)) (r : List g.Letter)
    (hr : r ∈ g.rels ∨ ∃ a, r = [a, g.inv1 a]) (hne : edgeStr S.lab P ++ edgeStr S.lab Q ≠ [])
    (h1 : g.Path s t (edgeStr S.lab P ++ edgeStr S.lab Q))
    (h2 : g.Path s t (edgeStr S.lab P ++ r ++ edgeStr S.lab Q)) :
    ∃ B B' Z : List (Tok S.m S.Γ), (∀ b ∈ B ++ B', S.lab b = none) ∧ B.length ≤ k - 1 ∧ B'.length ≤ k - 1 ∧
      Z.length ≤ ℓ ∧ edgeStr S.lab Z = r ∧
      ∃ e : S.path (P ++ Q) ⟶ S.path (P ++ B ++ Z ++ B' ++ Q), IsIsometry (DaggerKaroubi.monoidalDagger d) e := by
  by_cases hr0 : r = []
  · subst hr0
    refine ⟨[], [], [], by simp, by simp, by simp, by simp, rfl, ?_⟩
    rw [List.append_nil, List.append_nil, List.append_nil]
    exact ⟨𝟙 _, isIso_id _⟩
  obtain ⟨b, Z, hZf, hZl, hZr, i, hi⟩ := F.wit r hr hr0
  by_cases hfit : ∃ a₀ b₀, S.FitsFrom a₀ b₀ (P ++ Q)
  swap
  · exact ⟨[], [], Z, by simp, by simp, by simp, hZl, hZr, 0,
      isIso_of_id_zero (S.path_zero F.vanW F.vanC _ hfit) _⟩
  obtain ⟨a₀, b₀, hf⟩ := hfit
  obtain ⟨c, hP, hQ⟩ := (S.fits_append P Q).1 hf
  have hloop : g.Path (S.cls c) (S.cls c) r := loop_ins (S.vertex P hP) (S.vertex Q hQ) hne h1 h2
  have hcls : S.cls c = S.cls b := by
    have hv := S.vertex Z hZf
    rw [hZr] at hv
    exact path_start hloop hv hr0
  obtain ⟨B, hBc, hBl, cup, hcup⟩ := F.bridge c b hcls
  have hj : ract (unitK d (S.o c)) (S.path P) = 𝟙 _ ∨ lact (unitK d (S.o c)) (S.path Q) = 𝟙 _ := by
    by_cases hP0 : P = []
    · right
      subst hP0
      cases Q with
      | nil => exact (hne rfl).elim
      | cons q Q =>
        have hq : q.lu = c := hQ.1
        rw [← hq]
        exact S.path_cons_lact q Q
    · left
      exact S.path_ract P hP hP0
  obtain ⟨e, he⟩ := insert_witness hj B Z hcup hi
  refine ⟨B, dualW Tok.dual B, Z, ?_, hBl, by rw [length_dualW]; exact hBl, hZl, hZr, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hBc x hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
      exact S.lab_dual_none (hBc y hy)
  rw [show P ++ B ++ Z ++ dualW Tok.dual B ++ Q = P ++ (B ++ (Z ++ dualW Tok.dual B) ++ Q) by simp]
  have hA1 := listObjAppend_iso (d := DaggerKaroubi.monoidalDagger d) S.obj P Q
  have hA2 := listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger d) S.obj Z (dualW Tok.dual B)
  have hA3 := listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger d) S.obj B (Z ++ dualW Tok.dual B)
  have hA4 := listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger d) S.obj
    (B ++ (Z ++ dualW Tok.dual B)) Q
  have hA5 := listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger d) S.obj P
    (B ++ (Z ++ dualW Tok.dual B) ++ Q)
  exact ⟨listObjAppend S.obj P Q ≫ e ≫
    S.path P ◁ ((S.path B ◁ (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend S.obj Z (dualW Tok.dual B)) ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend S.obj B (Z ++ dualW Tok.dual B))) ▷ S.path Q ≫
      (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend S.obj (B ++ (Z ++ dualW Tok.dual B)) Q)) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend S.obj P (B ++ (Z ++ dualW Tok.dual B) ++ Q)),
    by isom⟩

/-- **Deletion** (for the neutral bound): `H ↪ H B Z_rᵛ Bᵛ` in its context. -/
theorem del_tok (F : CutFacts S k ℓ) (s t : Fin g.nv) (P H Q : List (Tok S.m S.Γ)) (r : List g.Letter)
    (hr : r ∈ g.rels ∨ ∃ a, r = [a, g.inv1 a]) (hH : edgeStr S.lab H = r)
    (h1 : g.Path s t (edgeStr S.lab P ++ r ++ edgeStr S.lab Q))
    (h2 : g.Path s t (edgeStr S.lab P ++ edgeStr S.lab Q)) :
    ∃ B Z : List (Tok S.m S.Γ), (∀ b ∈ B, S.lab b = none) ∧ B.length ≤ k - 1 ∧ Z.length ≤ ℓ ∧
      edgeStr S.lab Z = r ∧
      ∃ e : S.path (P ++ H ++ Q) ⟶
          S.path P ⊗ ((S.path H ⊗ (S.path B ⊗ S.path (dualW Tok.dual (B ++ Z)))) ⊗ S.path Q),
        IsIsometry (DaggerKaroubi.monoidalDagger d) e := by
  have hA1 := listObjAppend_iso (d := DaggerKaroubi.monoidalDagger d) S.obj P (H ++ Q)
  have hA2 := listObjAppend_iso (d := DaggerKaroubi.monoidalDagger d) S.obj H Q
  by_cases hr0 : r = []
  · subst hr0
    refine ⟨[], [], by simp, by simp, by simp, rfl, ?_⟩
    rw [List.append_assoc]
    exact ⟨listObjAppend S.obj P (H ++ Q) ≫ S.path P ◁ listObjAppend S.obj H Q ≫
      S.path P ◁ ((ρ_ _).inv ▷ _ ≫ (_ ◁ (λ_ _).inv) ▷ _), by isom⟩
  have hinv := inv_mem F hr
  have hinv0 : g.inv r ≠ [] := by
    intro h
    apply hr0
    have hl := LoopGraph.length_inv r
    rw [h] at hl
    exact List.length_eq_zero_iff.1 hl.symm
  obtain ⟨b, Z', hZf, hZl, hZr, i, hi⟩ := F.wit (g.inv r) hinv hinv0
  have hZ : edgeStr S.lab (dualW Tok.dual Z') = r := by
    rw [S.edgeStr_dualW, hZr, LoopGraph.inv_inv]
  have hZl' : (dualW Tok.dual Z').length ≤ ℓ := by rw [length_dualW]; exact hZl
  have hdd : dualW Tok.dual ([] ++ dualW Tok.dual Z') = Z' := by
    rw [List.nil_append, dualW_dualW Tok.dual Tok.dual_dual]
  by_cases hfit : ∃ a₀ b₀, S.FitsFrom a₀ b₀ (P ++ H ++ Q)
  swap
  · exact ⟨[], dualW Tok.dual Z', by simp, by simp, hZl', hZ, 0,
      isIso_of_id_zero (S.path_zero F.vanW F.vanC _ hfit) _⟩
  obtain ⟨a₀, b₀, hf⟩ := hfit
  obtain ⟨c₂, hPH, hQ⟩ := (S.fits_append (P ++ H) Q).1 hf
  obtain ⟨c₁, hP, hHf⟩ := (S.fits_append P H).1 hPH
  have hH0 : H ≠ [] := by
    rintro rfl; exact hr0 (by rw [← hH]; rfl)
  have hvH := S.vertex H hHf
  rw [hH] at hvH
  have hloop : g.Path (S.cls c₂) (S.cls c₂) r := loop_del hvH hr0 h1 h2
  have hcls : S.cls c₂ = S.cls b := by
    have hv := S.vertex Z' hZf
    rw [hZr] at hv
    exact path_start (LoopGraph.Path.inv hloop) hv hinv0
  obtain ⟨B, hBc, hBl, cup, hcup⟩ := F.bridge c₂ b hcls
  have hj : ract (unitK d (S.o c₂)) (S.path H) = 𝟙 _ ∨ lact (unitK d (S.o c₂)) (S.path Q) = 𝟙 _ :=
    Or.inl (S.path_ract H hHf hH0)
  obtain ⟨e, he⟩ := insert_witness hj B Z' hcup hi
  refine ⟨B, dualW Tok.dual Z', hBc, hBl, hZl', hZ, ?_⟩
  rw [dualW_append, dualW_dualW Tok.dual Tok.dual_dual, List.append_assoc]
  have hA3 := listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger d) S.obj Z' (dualW Tok.dual B)
  exact ⟨listObjAppend S.obj P (H ++ Q) ≫ S.path P ◁ listObjAppend S.obj H Q ≫ S.path P ◁ e ≫
    S.path P ◁ ((α_ _ _ _).inv ≫ (S.path H ◁ (S.path B ◁
      (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend S.obj Z' (dualW Tok.dual B)))) ▷ S.path Q),
    by isom⟩

end CutSetting

end SymPlGH.Decision.Loops.Cut
