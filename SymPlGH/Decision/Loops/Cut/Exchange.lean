module

public import SymPlGH.Decision.Loops.Cut.Setting

/-!
# The corner exchange at cut letters (Section 44)

Section 44, the corner exchange: if letters remain on both sides, the last ones are corners of one and
the same `U = W` or `Wᵛ`, and their left ends lie under a common position `c`. Present the object between them
and take each chain word of the presentation. The piece obtained then embeds into
`z_c U (P₁⋯P_j) Uᵛ z_c ≃ (P₁⋯P_j) z_c U Uᵛ z_c`.
Indeed one may first include the cut letters into the full letters with the indicated outer cuts. The
isomorphism moves the individual chains past `U` and uses diagonality at the position cuts. The
final pair embeds into two chains, so the cost is `j + 2` (Section 44).

* `path_incl_uncut`: a word of cut chains includes isometrically into the uncut chain word (also the step of
  Section 44 that applies the pair comparisons to uncut chain words);
* `pass_uncut`: the letter `U`, cut on the left by a position, passes an uncut chain word (Section 44, the position
  cuts commuting with the chains);
* `row_uncut`: an uncut chain word is the orthogonal sum of its cut chain words, one for each choice of simple
  units at its joins and ends (the simple units sum to one);
* `exchTok`: the corner exchange for one pair of cut letters with equal edge letters around one chain word.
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

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {g : LoopGraph}

namespace CutSetting

variable (S : CutSetting g d)

/-- The chain of a cut chain; `none` for a cut letter. -/
def chainOf : Tok S.m S.Γ → Option S.Γ
  | .ltr _ _ _ => none
  | .chn _ s _ => some s

/-- The chain word underlying a word of cut chains. -/
def chainsOf (V : List (Tok S.m S.Γ)) : List S.Γ := V.filterMap S.chainOf

/-- A list of unlabelled tokens has as many chains as tokens. -/
theorem chainsOf_length : ∀ (V : List (Tok S.m S.Γ)), (∀ v ∈ V, S.lab v = none) →
    (S.chainsOf V).length = V.length
  | [], _ => rfl
  | v :: V, hV => by
    obtain ⟨i, s, j, rfl⟩ := S.lab_eq_none (hV v List.mem_cons_self)
    have := chainsOf_length V fun w hw => hV w (List.mem_cons_of_mem _ hw)
    simp only [chainsOf, List.filterMap_cons, chainOf, List.length_cons] at this ⊢
    rw [this]

/-- **A word of cut chains includes isometrically into the uncut chain word** (Section 44: the pair
comparisons are applied to the uncut chain words). -/
theorem path_incl_uncut : ∀ (V : List (Tok S.m S.Γ)), (∀ v ∈ V, S.lab v = none) →
    ∃ e : S.path V ⟶ S.uncut (S.chainsOf V), IsIsometry (DaggerKaroubi.monoidalDagger d) e
  | [], _ => ⟨𝟙 _, isIso_id _⟩
  | v :: V, hV => by
    obtain ⟨i, s, j, rfl⟩ := S.lab_eq_none (hV v List.mem_cons_self)
    obtain ⟨e, he⟩ := path_incl_uncut V fun w hw => hV w (List.mem_cons_of_mem _ hw)
    have hi := inclLe_iso (d := d) (X := S.chain s) (p := S.tproj (.chn i s j)) (q := 𝟙 _)
      (cutP_idem (S.o_proj _) (S.o_proj _) _) (cutP_sa (S.o_proj _) (S.o_proj _) _) (Category.id_comp _)
      (d.adjoint_id _) (Category.comp_id _)
    exact ⟨inclLe (cutP_idem (S.o_proj _) (S.o_proj _) _) (cutP_sa (S.o_proj _) (S.o_proj _) _)
      (Category.id_comp _) (d.adjoint_id _) (Category.comp_id _) ▷ _ ≫ _ ◁ e, by isom⟩

variable {S} {k ℓ : ℕ}

/-- The letter `U`, cut on the left by a position, passes a chain (Section 44, the position cuts commuting with the
chains). -/
theorem pass_full (F : CutFacts S k ℓ) (c : g.Pos) (u : Bool) (s : S.Γ) :
    ∃ e : S.posL c u ⊗ S.full s ⟶ S.full s ⊗ S.posL c u, IsIsometry (DaggerKaroubi.monoidalDagger d) e := by
  obtain ⟨f, hf⟩ := F.pass u s
  have h : (S.posL c u ⊗ S.full s).obj.p ≫ f = f ≫ (S.full s ⊗ S.posL c u).obj.p := by
    change (lact (S.z c) (S.U u) ⊗ₘ 𝟙 (S.chain s)) ≫ f = f ≫ (𝟙 (S.chain s) ⊗ₘ lact (S.z c) (S.U u))
    rw [tensorHom_id, id_tensorHom, ← lact_tensor, lact_natural, lact_tensor, F.diag, ← whiskerLeft_lact]
  exact ⟨ofUnder _ _ f h, ofUnder_iso (d := d) (S.posL c u ⊗ S.full s) (S.full s ⊗ S.posL c u) f h hf⟩

/-- **The letter `U`, cut on the left by a position, passes an uncut chain word** (Section 44,
the corner exchange: the isomorphism moves the individual chains past `U`). -/
theorem pass_uncut (F : CutFacts S k ℓ) (c : g.Pos) (u : Bool) :
    ∀ w : List S.Γ, ∃ e : S.posL c u ⊗ S.uncut w ⟶ S.uncut w ⊗ S.posL c u,
      IsIsometry (DaggerKaroubi.monoidalDagger d) e
  | [] => ⟨(ρ_ _).hom ≫ (λ_ _).inv, by isom⟩
  | s :: w => by
    obtain ⟨π, hπ⟩ := pass_full F c u s
    obtain ⟨Φ, hΦ⟩ := pass_uncut F c u w
    exact ⟨(α_ _ _ _).inv ≫ π ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ Φ ≫ (α_ _ _ _).inv, by isom⟩

variable (S)

/-- The pairs of simple units. -/
def unitPairs : List (Fin S.m × Fin S.m) :=
  (List.finRange S.m).flatMap fun a => (List.finRange S.m).map fun b => (a, b)

/-- **The cut chain words over a chain word**: one for each choice of simple units at its joins and ends. -/
def cutWords : List S.Γ → List (List (Tok S.m S.Γ))
  | [] => [[]]
  | s :: w => ((S.unitPairs.flatMap fun ab => (cutWords w).map fun W => (ab, W)).map
      fun p => .chn p.1.1 s p.1.2 :: p.2)

/-- Every cut word of `w` has the length of `w` and consists of unlabelled tokens. -/
theorem cutWords_spec : ∀ (w : List S.Γ), ∀ W ∈ S.cutWords w, W.length = w.length ∧ ∀ v ∈ W, S.lab v = none
  | [], W, hW => by
    rw [cutWords, List.mem_singleton] at hW
    subst hW; exact ⟨rfl, by simp⟩
  | s :: w, W, hW => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hW
    obtain ⟨ab, -, hp'⟩ := List.mem_flatMap.1 hp
    obtain ⟨W'', hW'', rfl⟩ := List.mem_map.1 hp'
    obtain ⟨h1, h2⟩ := cutWords_spec w W'' hW''
    refine ⟨by simp [h1], ?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · rfl
    · exact h2 v hv

/-- A chain is the orthogonal sum of its cuts by pairs of simple units. -/
theorem row_full (s : S.Γ) :
    RowIso (DaggerKaroubi.monoidalDagger d) (S.full s) (fun ab : Fin S.m × Fin S.m => S.obj (.chn ab.1 s ab.2))
      S.unitPairs := by
  have hf : ∀ ab : Fin S.m × Fin S.m, (S.full s).obj.p ≫ S.tproj (.chn ab.1 s ab.2) =
      S.tproj (.chn ab.1 s ab.2) ≫ (S.obj (.chn ab.1 s ab.2)).obj.p := fun ab => by
    change 𝟙 _ ≫ S.tproj (.chn ab.1 s ab.2) = S.tproj (.chn ab.1 s ab.2) ≫ S.tproj (.chn ab.1 s ab.2)
    rw [Category.id_comp, S.tproj_idem]
  refine ⟨S.unitPairs.map fun ab => ⟨ab, ofUnder (S.full s) (S.obj (.chn ab.1 s ab.2))
    (S.tproj (.chn ab.1 s ab.2)) (hf ab)⟩, by simp [Function.comp_def], ?_⟩
  apply und_injective
  have hab : ∀ ab : Fin S.m × Fin S.m,
      und (ofUnder (S.full s) (S.obj (.chn ab.1 s ab.2)) (S.tproj (.chn ab.1 s ab.2)) (hf ab) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (ofUnder (S.full s) (S.obj (.chn ab.1 s ab.2)) (S.tproj (.chn ab.1 s ab.2)) (hf ab))) =
        cutP (S.o ab.1) (S.o ab.2) (S.chain s) := by
    intro ab
    rw [und_comp, und_adjoint, und_ofUnder]
    change (𝟙 _ ≫ S.tproj (.chn ab.1 s ab.2)) ≫ d.adjoint (𝟙 _ ≫ S.tproj (.chn ab.1 s ab.2)) = _
    rw [Category.id_comp, S.tproj_sa, S.tproj_idem]
    rfl
  rw [gram_map' (F := fun ab : Fin S.m × Fin S.m => S.obj (.chn ab.1 s ab.2))
      (f := fun ab => ofUnder (S.full s) (S.obj (.chn ab.1 s ab.2)) (S.tproj (.chn ab.1 s ab.2)) (hf ab)),
    und_listSum_map]
  simp only [hab]
  rw [unitPairs, listSum_flatMap]
  have hb : ∀ a : Fin S.m, (((List.finRange S.m).map fun b => (a, b)).map
      fun ab : Fin S.m × Fin S.m => cutP (S.o ab.1) (S.o ab.2) (S.chain s)).sum = lact (S.o a) (S.chain s) := by
    intro a
    rw [List.map_map]
    change ((List.finRange S.m).map fun b => lact (S.o a) (S.chain s) ≫ ract (S.o b) (S.chain s)).sum = _
    rw [← Fin.sum_univ_def, ← Preadditive.comp_sum, ← ract_finsum, S.o_sum, ract_id', Category.comp_id]
  simp only [hb]
  rw [← Fin.sum_univ_def, ← lact_finsum, S.o_sum, lact_id']
  rfl

/-- **An uncut chain word is the orthogonal sum of its cut chain words.** -/
theorem row_uncut : ∀ w : List S.Γ, RowIso (DaggerKaroubi.monoidalDagger d) (S.uncut w) S.path (S.cutWords w)
  | [] => ⟨[⟨[], 𝟙 _⟩], rfl, by simp [gram, (DaggerKaroubi.monoidalDagger d).adjoint_id]⟩
  | s :: w => by
    have h := (S.row_full s).tensor (row_uncut w)
    refine h.map (G := S.path) (fun p => .chn p.1.1 s p.1.2 :: p.2)
      (fun p => 𝟙 (S.obj (.chn p.1.1 s p.1.2) ⊗ S.path p.2)) ?_
    intro _ _
    exact isIso_id _

/-- The product of an uncut chain word with two chains is an uncut chain word. -/
theorem uncut_snoc2 (w : List S.Γ) (s s' : S.Γ) :
    ∃ e : S.uncut w ⊗ (S.full s ⊗ S.full s') ⟶ S.uncut (w ++ [s, s']),
      IsIsometry (DaggerKaroubi.monoidalDagger d) e := by
  have h := listObjAppend_adj_iso (d := DaggerKaroubi.monoidalDagger d) S.full w [s, s']
  exact ⟨S.uncut w ◁ (S.full s ◁ (ρ_ _).inv) ≫
    (DaggerKaroubi.monoidalDagger d).adjoint (listObjAppend S.full w [s, s']), by isom⟩

variable {S}

/-- Two letter tokens with the same label have the same orientation and their units lie in the same
    part. -/
theorem lab_ltr_eq {i i' j j' : Fin S.m} {u u' : Bool} {x : g.Letter} (h : S.lab (.ltr i u j) = some x)
    (h' : S.lab (.ltr i' u' j') = some x) : u = u' ∧ g.part (S.cls i) = g.part (S.cls i') := by
  cases u <;> cases u' <;> simp only [lab, Option.some.injEq] at h h' <;> rw [← h'] at h <;>
    simp only [Prod.mk.injEq] at h
  · exact ⟨rfl, by rw [h.1]⟩
  · exact absurd h.2.2 (by decide)
  · exact absurd h.2.2 (by decide)
  · exact ⟨rfl, h.2.1⟩

/-- **The corner exchange** (Section 44): two cut letters with equal edge letters
around a word `V` of cut chains embed in a sum of cut chain words of length `|V| + 2`. -/
theorem exchTok (F : CutFacts S k ℓ) (t t' : Tok S.m S.Γ) (x : g.Letter) (V : List (Tok S.m S.Γ))
    (ht : S.lab t = some x) (ht' : S.lab t' = some x) (hV : ∀ v ∈ V, S.lab v = none) :
    ∃ Ws : List (List (Tok S.m S.Γ)), (∀ W ∈ Ws, W.length ≤ V.length + 2 ∧ ∀ w ∈ W, S.lab w = none) ∧
      RowIso (DaggerKaroubi.monoidalDagger d) (S.path [t] ⊗ (S.path V ⊗ S.path [t'.dual])) S.path Ws := by
  rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
  swap
  · simp [lab] at ht
  rcases t' with ⟨i', u', j'⟩ | ⟨i', s', j'⟩
  swap
  · simp [lab] at ht'
  obtain ⟨rfl, hc⟩ := lab_ltr_eq ht ht'
  set c := g.part (S.cls i) with hcdef
  -- the cut letters include into the position-cut letters
  have h1 := inclLe_iso (d := d) (X := S.U u) (p := S.tproj (.ltr i u j)) (q := lact (S.z c) (S.U u))
    (cutP_idem (S.o_proj _) (S.o_proj _) _) (cutP_sa (S.o_proj _) (S.o_proj _) _)
    (lact_idem (S.z_proj c) _) (lact_sa (S.z_proj c) _) (by
      change cutP (S.o i) (S.o j) (S.U u) ≫ lact (S.z c) (S.U u) = cutP (S.o i) (S.o j) (S.U u)
      unfold cutP
      rw [Category.assoc, ← lact_natural, ← Category.assoc, lact_comp, S.o_le i])
  have h2 := inclLe_iso (d := d) (X := S.U (!u)) (p := S.tproj (.ltr j' (!u) i'))
    (q := ract (S.z c) (S.U (!u))) (cutP_idem (S.o_proj _) (S.o_proj _) _)
    (cutP_sa (S.o_proj _) (S.o_proj _) _) (ract_idem (S.z_proj c) _) (ract_sa (S.z_proj c) _) (by
      change cutP (S.o j') (S.o i') (S.U (!u)) ≫ ract (S.z c) (S.U (!u)) = cutP (S.o j') (S.o i') (S.U (!u))
      unfold cutP
      rw [Category.assoc, ract_comp, hc, S.o_le i'])
  obtain ⟨e3, h3⟩ := S.path_incl_uncut V hV
  obtain ⟨Φ, hΦ⟩ := pass_uncut F c u (S.chainsOf V)
  obtain ⟨s, s', f, hf⟩ := F.pair c u
  obtain ⟨e4, h4⟩ := S.uncut_snoc2 (S.chainsOf V) s s'
  let i1 := inclLe (d := d) (X := S.U u) (p := S.tproj (.ltr i u j)) (q := lact (S.z c) (S.U u))
    (cutP_idem (S.o_proj _) (S.o_proj _) _) (cutP_sa (S.o_proj _) (S.o_proj _) _)
    (lact_idem (S.z_proj c) _) (lact_sa (S.z_proj c) _) (by
      change cutP (S.o i) (S.o j) (S.U u) ≫ lact (S.z c) (S.U u) = cutP (S.o i) (S.o j) (S.U u)
      unfold cutP
      rw [Category.assoc, ← lact_natural, ← Category.assoc, lact_comp, S.o_le i])
  let i2 := inclLe (d := d) (X := S.U (!u)) (p := S.tproj (.ltr j' (!u) i'))
    (q := ract (S.z c) (S.U (!u))) (cutP_idem (S.o_proj _) (S.o_proj _) _)
    (cutP_sa (S.o_proj _) (S.o_proj _) _) (ract_idem (S.z_proj c) _) (ract_sa (S.z_proj c) _) (by
      change cutP (S.o j') (S.o i') (S.U (!u)) ≫ ract (S.z c) (S.U (!u)) = cutP (S.o j') (S.o i') (S.U (!u))
      unfold cutP
      rw [Category.assoc, ract_comp, hc, S.o_le i'])
  have hi1 : IsIsometry (DaggerKaroubi.monoidalDagger d) i1 := h1
  have hi2 : IsIsometry (DaggerKaroubi.monoidalDagger d) i2 := h2
  let E : S.path [.ltr i u j] ⊗ (S.path V ⊗ S.path [(Tok.ltr i' u j').dual]) ⟶
      S.uncut (S.chainsOf V ++ [s, s']) :=
    (i1 ▷ _) ▷ _ ≫ _ ◁ (e3 ▷ _ ≫ _ ◁ (i2 ▷ _)) ≫ (ρ_ _).hom ▷ _ ≫ _ ◁ (_ ◁ (ρ_ _).hom) ≫
      (α_ _ _ _).inv ≫ Φ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ f ≫ e4
  have hE : IsIsometry (DaggerKaroubi.monoidalDagger d) E := by isom
  refine ⟨S.cutWords (S.chainsOf V ++ [s, s']), ?_, (S.row_uncut _).comp hE⟩
  intro W hW
  obtain ⟨hl, hc'⟩ := S.cutWords_spec _ W hW
  refine ⟨?_, hc'⟩
  rw [hl, List.length_append, S.chainsOf_length V hV]
  simp

end CutSetting

end SymPlGH.Decision.Loops.Cut
