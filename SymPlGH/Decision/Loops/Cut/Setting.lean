module

public import SymPlGH.Decision.Loops.Cut.Tokens
public import SymPlGH.Decision.Loops.Cut.Ranges

/-!
# Cut letters and chains at simple units (Section 44)

Theorem 44.3 and Section 44. The unit `K` splits into simple units `o_i`
(Section 44), each in a vertex class (Theorem 44.3) under one position `z_c`. An occurrence in a cut path
(`Tok`) is a cut letter `o_i U o_j` of `U = W` or `U = Wᵛ`, or a cut chain `o_i P_s o_j`; its object is the
range of the product of the two unit actions (`CutSetting.obj`). Token words are read in product order: the
edge letter of a cut letter (`CutSetting.lab`) is the inverse of its label in Theorem 44.3, which reads
rightmost first, so that the edge string of a cut path is a path of the loop graph from the class of its left
unit to the class of its right unit (`CutSetting.vertex`).

`CutFacts` collects what Theorem 44.3 and Section 44 give at the natural category: the position cuts commute
with the chains, the chains pass the letters, the diagonal pair `z_c U Uᵛ z_c` embeds into two
chains, cut letters and cut chains between units whose classes do not match vanish
(Theorem 44.3), units of one class are joined by chain paths of length at most `k - 1` with their cups,
and every listed relator and every free pair has a witnessing loop of length at most `ℓ` containing
its unit (Section 44).

A token word that does not fit — a join between different simple units, or an occurrence whose classes do not
match its label — is a zero object (`CutSetting.path_zero`).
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

/-- **An occurrence in a cut path** (Section 44): the cut letter `o_i U_u o_j` of `W` (`u = true`)
or of `Wᵛ` (`u = false`) between the simple units `o_i`, `o_j`, or the cut chain `o_i P_s o_j`. -/
inductive Tok (m : ℕ) (Γ : Type) : Type
  | ltr (i : Fin m) (u : Bool) (j : Fin m)
  | chn (i : Fin m) (s : Γ) (j : Fin m)

namespace Tok

variable {m : ℕ} {Γ : Type}

/-- The left simple unit. -/
def lu : Tok m Γ → Fin m
  | ltr i _ _ => i
  | chn i _ _ => i

/-- The right simple unit. -/
def ru : Tok m Γ → Fin m
  | ltr _ _ j => j
  | chn _ _ j => j

/-- The dual occurrence; the chains are self-dual (Section 44). -/
def dual : Tok m Γ → Tok m Γ
  | ltr i u j => ltr j (!u) i
  | chn i s j => chn j s i

/-- The dual of the dual of a token is the token. -/
theorem dual_dual (t : Tok m Γ) : t.dual.dual = t := by
  cases t <;> simp [dual]

end Tok

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The simple units, positions, letters and chains of Theorem 44.3 and Section 44.** -/
structure CutSetting (g : LoopGraph) (d : MonoidalDagger C) where
  /-- The number of simple units (Section 44). -/
  m : ℕ
  /-- The simple units: orthogonal self-adjoint idempotents of the unit with sum one. -/
  o : Fin m → (𝟙_ C ⟶ 𝟙_ C)
  o_proj : ∀ i, UnitProj d (o i)
  o_orth : ∀ i j, i ≠ j → o i ≫ o j = 0
  o_sum : ∑ i, o i = 𝟙 (𝟙_ C)
  /-- The vertex class of a simple unit Theorem 44.3. -/
  cls : Fin m → Fin g.nv
  /-- The position projections (Section 15). -/
  z : g.Pos → (𝟙_ C ⟶ 𝟙_ C)
  z_proj : ∀ c, UnitProj d (z c)
  /-- Every vertex lies under one position (Theorem 44.3, the position cuts commuting with the chains). -/
  o_le : ∀ i, o i ≫ z (g.part (cls i)) = o i
  /-- The letters `W` (`true`) and `Wᵛ` (`false`). -/
  U : Bool → C
  /-- The full chains (Section 44). -/
  Γ : Type
  chain : Γ → C

namespace CutSetting

variable {d : MonoidalDagger C} {g : LoopGraph} (S : CutSetting g d)

/-- The edge letter of an occurrence, in product order: the cut letter `o_i W o_j` is the reverse `W`-edge from
the class of `o_j` to the position of `o_i`, traversed from the class of `o_i` to the class of `o_j`; the cut
letter `o_i Wᵛ o_j` is the `W`-edge from the class of `o_i` to the position of `o_j`. Chains have no letter. -/
def lab : Tok S.m S.Γ → Option g.Letter
  | .ltr i true j => some (S.cls j, g.part (S.cls i), false)
  | .ltr i false j => some (S.cls i, g.part (S.cls j), true)
  | .chn _ _ _ => none

/-- The classes of the units of a cut letter match its edge Theorem 44.3. -/
def LetterOk (i : Fin S.m) : Bool → Fin S.m → Prop
  | true, j => S.cls i = g.edge (g.part (S.cls i)) (S.cls j)
  | false, j => S.cls j = g.edge (g.part (S.cls j)) (S.cls i)

/-- The classes of the units of an occurrence match its label. -/
def ok : Tok S.m S.Γ → Prop
  | .ltr i u j => S.LetterOk i u j
  | .chn i _ j => S.cls i = S.cls j

/-- The object carrying an occurrence. -/
@[reducible] def tobj : Tok S.m S.Γ → C
  | .ltr _ u _ => S.U u
  | .chn _ s _ => S.chain s

/-- The cut projection of an occurrence: the product of the actions of its two units. -/
abbrev tproj (t : Tok S.m S.Γ) : S.tobj t ⟶ S.tobj t := cutP (S.o t.lu) (S.o t.ru) (S.tobj t)

/-- **The object of an occurrence**: the range of its cut projection. -/
abbrev obj (t : Tok S.m S.Γ) : TargetRanges d :=
  rng d (S.tobj t) (S.tproj t) (cutP_idem (S.o_proj _) (S.o_proj _) _) (cutP_sa (S.o_proj _) (S.o_proj _) _)

/-- The cut path of a word of occurrences. -/
abbrev path (X : List (Tok S.m S.Γ)) : TargetRanges d := listObj S.obj X

/-- The letter `U` cut on the left by the position `z_c`. -/
abbrev posL (c : g.Pos) (u : Bool) : TargetRanges d :=
  rng d (S.U u) (lact (S.z c) (S.U u)) (lact_idem (S.z_proj c) _) (lact_sa (S.z_proj c) _)

/-- The letter `U` cut on the right by the position `z_c`. -/
abbrev posR (c : g.Pos) (u : Bool) : TargetRanges d :=
  rng d (S.U u) (ract (S.z c) (S.U u)) (ract_idem (S.z_proj c) _) (ract_sa (S.z_proj c) _)

/-- The full chain. -/
abbrev full (s : S.Γ) : TargetRanges d := rng d (S.chain s) (𝟙 _) (Category.id_comp _) (d.adjoint_id _)

/-- The uncut chain word. -/
abbrev uncut (w : List S.Γ) : TargetRanges d := listObj S.full w

/-- **A fitting token word from the unit `a` to the unit `b`**: consecutive units match and every occurrence has
units of the classes of its label. -/
def FitsFrom : Fin S.m → Fin S.m → List (Tok S.m S.Γ) → Prop
  | a, b, [] => a = b
  | a, b, t :: X => t.lu = a ∧ S.ok t ∧ FitsFrom t.ru b X

/-- The projection of every token is idempotent. -/
theorem tproj_idem (t : Tok S.m S.Γ) : S.tproj t ≫ S.tproj t = S.tproj t :=
  cutP_idem (S.o_proj _) (S.o_proj _) _

/-- The projection of every token is self-adjoint. -/
theorem tproj_sa (t : Tok S.m S.Γ) : d.adjoint (S.tproj t) = S.tproj t :=
  cutP_sa (S.o_proj _) (S.o_proj _) _

/-! ### Labels -/

/-- The label of the dual token is the inverse letter of the label. -/
theorem lab_dual (t : Tok S.m S.Γ) : S.lab t.dual = (S.lab t).map g.inv1 := by
  rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
  · cases u <;> rfl
  · rfl

/-- An unlabelled token is a chain token. -/
theorem lab_eq_none {t : Tok S.m S.Γ} (h : S.lab t = none) : ∃ i s j, t = .chn i s j := by
  rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
  · cases u <;> simp [lab] at h
  · exact ⟨i, s, j, rfl⟩

/-- The dual of an unlabelled token is unlabelled. -/
theorem lab_dual_none {t : Tok S.m S.Γ} (h : S.lab t = none) : S.lab t.dual = none := by
  rw [lab_dual, h]; rfl

/-- The dual of an admissible token is admissible. -/
theorem ok_dual {t : Tok S.m S.Γ} (h : S.ok t) : S.ok t.dual := by
  rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
  · cases u <;> exact h
  · exact (show S.cls i = S.cls j from h).symm

/-- The edge string of a labelled token is its label. -/
theorem edgeStr_single {t : Tok S.m S.Γ} {a : g.Letter} (ht : S.lab t = some a) : edgeStr S.lab [t] = [a] := by
  simp [edgeStr, ht]

/-- The edge string of a labelled token and its dual is the letter and its inverse. -/
theorem edgeStr_pair {t : Tok S.m S.Γ} {a : g.Letter} (ht : S.lab t = some a) :
    edgeStr S.lab [t, t.dual] = [a, g.inv1 a] := by
  simp [edgeStr, ht, lab_dual]

/-- The edge string of the dual word is the inverse of the edge string. -/
theorem edgeStr_dualW (Y : List (Tok S.m S.Γ)) :
    edgeStr S.lab (dualW Tok.dual Y) = g.inv (edgeStr S.lab Y) := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    have e : dualW Tok.dual (y :: Y) = dualW Tok.dual Y ++ [y.dual] := by simp [dualW]
    rw [e, ChainLengths.edgeStr_append, ih]
    have e2 : edgeStr S.lab (y :: Y) = edgeStr S.lab [y] ++ edgeStr S.lab Y :=
      ChainLengths.edgeStr_append S.lab [y] Y
    rw [e2, LoopGraph.inv_append]
    congr 1
    simp only [edgeStr, List.filterMap_cons, List.filterMap_nil, lab_dual]
    cases S.lab y <;> rfl

/-- The edge string of a token word is not longer than the word. -/
theorem length_edgeStr_le (X : List (Tok S.m S.Γ)) : (edgeStr S.lab X).length ≤ X.length :=
  List.length_filterMap_le _ _

/-- **The edge string of a fitting token word is a path of the loop graph between the classes of its end
units** (Theorem 44.3). -/
theorem vertex : ∀ {a b : Fin S.m} (X : List (Tok S.m S.Γ)), S.FitsFrom a b X →
    g.Path (S.cls a) (S.cls b) (edgeStr S.lab X)
  | a, b, [], h => by
    have : a = b := h
    subst this; rfl
  | a, b, t :: X, ⟨hl, hok, hX⟩ => by
    subst hl
    have ih := vertex X hX
    rw [show t :: X = [t] ++ X from rfl, ChainLengths.edgeStr_append]
    refine LoopGraph.Path.append ?_ ih
    rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
    · cases u
      · have hok' : S.cls j = g.edge (g.part (S.cls j)) (S.cls i) := hok
        exact ⟨rfl, show g.edge _ _ = _ from hok'.symm⟩
      · have hok' : S.cls i = g.edge (g.part (S.cls i)) (S.cls j) := hok
        exact ⟨show g.edge _ _ = _ from hok'.symm, rfl⟩
    · have hok' : S.cls i = S.cls j := hok
      show S.cls i = S.cls j
      exact hok'

/-- A concatenation fits from `a` to `b` exactly when the parts fit through some middle unit. -/
theorem fits_append : ∀ {a b : Fin S.m} (X Y : List (Tok S.m S.Γ)),
    S.FitsFrom a b (X ++ Y) ↔ ∃ c, S.FitsFrom a c X ∧ S.FitsFrom c b Y
  | a, b, [], Y => ⟨fun h => ⟨a, rfl, h⟩, fun ⟨c, hc, h⟩ => by
      have : a = c := hc
      subst this; exact h⟩
  | a, b, t :: X, Y => by
    show (t.lu = a ∧ S.ok t ∧ S.FitsFrom t.ru b (X ++ Y)) ↔ _
    rw [fits_append X Y]
    constructor
    · rintro ⟨h1, h2, c, h3, h4⟩; exact ⟨c, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨c, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, c, h3, h4⟩

/-! ### Absorption of units -/

/-- The left unit of a token acts as the identity on its object. -/
theorem obj_lact (t : Tok S.m S.Γ) : lact (unitK d (S.o t.lu)) (S.obj t) = 𝟙 _ :=
  lact_unitK_eq_id (lact_cutP (S.o_proj _) _)

/-- The right unit of a token acts as the identity on its object. -/
theorem obj_ract (t : Tok S.m S.Γ) : ract (unitK d (S.o t.ru)) (S.obj t) = 𝟙 _ :=
  ract_unitK_eq_id (ract_cutP (S.o_proj _) _)

/-- The left unit of the first token acts as the identity on the path object. -/
theorem path_cons_lact (t : Tok S.m S.Γ) (X : List (Tok S.m S.Γ)) :
    lact (unitK d (S.o t.lu)) (S.path (t :: X)) = 𝟙 _ := by
  show lact _ (S.obj t ⊗ S.path X) = _
  rw [lact_tensor, obj_lact, id_whiskerRight]

/-- The final unit of a fitting nonempty word acts as the identity on its path object on the right. -/
theorem path_ract : ∀ {a b : Fin S.m} (X : List (Tok S.m S.Γ)), S.FitsFrom a b X → X ≠ [] →
    ract (unitK d (S.o b)) (S.path X) = 𝟙 _
  | _, _, [], _, h => absurd rfl h
  | a, b, [t], ⟨_, _, hb⟩, _ => by
    have hb' : t.ru = b := hb
    subst hb'
    show ract _ (S.obj t ⊗ 𝟙_ _) = _
    rw [ract_tensor, ract_unit, ← lact_unit (unitK d (S.o t.ru)), whiskerLeft_lact, obj_ract,
      id_whiskerRight]
  | a, b, t :: t' :: X, ⟨_, _, hX⟩, _ => by
    show ract _ (S.obj t ⊗ S.path (t' :: X)) = _
    rw [ract_tensor, path_ract (t' :: X) hX (List.cons_ne_nil _ _), MonoidalCategory.whiskerLeft_id]

/-! ### Zero objects -/

/-- An occurrence whose units do not match its label is a zero object Theorem 44.3. -/
theorem obj_zero (vanW : ∀ i u j, ¬ S.LetterOk i u j → lact (S.o i) (S.U u) ≫ ract (S.o j) (S.U u) = 0)
    (vanC : ∀ i s j, S.cls i ≠ S.cls j → lact (S.o i) (S.chain s) ≫ ract (S.o j) (S.chain s) = 0)
    {t : Tok S.m S.Γ} (h : ¬ S.ok t) : 𝟙 (S.obj t) = 0 := by
  apply rng_id_zero
  rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
  · exact vanW i u j h
  · exact vanC i s j h

/-- **A token word that does not fit is a zero object** (compression keeps the matching units). -/
theorem path_zero (vanW : ∀ i u j, ¬ S.LetterOk i u j → lact (S.o i) (S.U u) ≫ ract (S.o j) (S.U u) = 0)
    (vanC : ∀ i s j, S.cls i ≠ S.cls j → lact (S.o i) (S.chain s) ≫ ract (S.o j) (S.chain s) = 0) :
    ∀ X : List (Tok S.m S.Γ), (¬ ∃ a b, S.FitsFrom a b X) → 𝟙 (S.path X) = 0
  | [], h => by
    have hm : IsEmpty (Fin S.m) := ⟨fun a => h ⟨a, a, rfl⟩⟩
    apply und_injective
    change 𝟙 (𝟙_ C) = 0
    rw [← S.o_sum]
    simp
  | t :: X, h => by
    show 𝟙 (S.obj t ⊗ S.path X) = 0
    by_cases hok : S.ok t
    · by_cases hX : ∃ a b, S.FitsFrom a b X
      · obtain ⟨a, b, hab⟩ := hX
        have hne : a ≠ t.ru := by
          rintro rfl
          exact h ⟨t.lu, b, rfl, hok, hab⟩
        rcases X with _ | ⟨t', X⟩
        · have : a = b := hab
          subst this
          exact absurd ⟨t.lu, t.ru, rfl, hok, rfl⟩ h
        · have hl : t'.lu = a := hab.1
          refine tensor_id_zero (S.obj_ract t) (?_ : lact (unitK d (S.o t'.lu)) (S.path (t' :: X)) = 𝟙 _) ?_
          · exact S.path_cons_lact t' X
          · rw [hl]; exact S.o_orth _ _ (Ne.symm hne)
      · exact tensor_id_zero_right (path_zero vanW vanC X hX)
    · exact tensor_id_zero_left (S.obj_zero vanW vanC hok)

end CutSetting

/-- **The facts of Theorem 44.3 and Section 44 at the cut letters and chains**, for the self-adjoint ranges with
the inherited adjoint. -/
structure CutFacts {d : MonoidalDagger C} {g : LoopGraph} (S : CutSetting g d) (k ℓ : ℕ) : Prop where
  /-- Section 15: the position cuts commute with the chains. -/
  diag : ∀ c s, lact (S.z c) (S.chain s) = ract (S.z c) (S.chain s)
  /-- Sections 15 and 44: the chains pass the letters. -/
  pass : ∀ u s, ∃ f : S.U u ⊗ S.chain s ⟶ S.chain s ⊗ S.U u, IsIsometry d f
  /-- Section 44: the diagonal pair `z_c U Uᵛ z_c` embeds into two chains. -/
  pair : ∀ (c : g.Pos) (u : Bool), ∃ (s s' : S.Γ) (f : S.posL c u ⊗ S.posR c (!u) ⟶ S.full s ⊗ S.full s'),
    IsIsometry (DaggerKaroubi.monoidalDagger d) f
  /-- Theorem 44.3: a cut letter between units whose classes do not match its edge vanishes. -/
  vanW : ∀ i u j, ¬ S.LetterOk i u j → lact (S.o i) (S.U u) ≫ ract (S.o j) (S.U u) = 0
  /-- Theorem 44.3: a cut chain between units of different classes vanishes. -/
  vanC : ∀ i s j, S.cls i ≠ S.cls j → lact (S.o i) (S.chain s) ≫ ract (S.o j) (S.chain s) = 0
  /-- Section 44: two units of one class are joined by a chain path of length at most `k - 1`, with the
  normalized cup of the path (the cup of `B`). -/
  bridge : ∀ a b, S.cls a = S.cls b → ∃ B : List (Tok S.m S.Γ), (∀ t ∈ B, S.lab t = none) ∧ B.length ≤ k - 1 ∧
    ∃ c : unitObj (S.o_proj a) ⟶ S.path B ⊗ (unitObj (S.o_proj b) ⊗ S.path (dualW Tok.dual B)),
      IsIsometry (DaggerKaroubi.monoidalDagger d) c
  /-- Section 44 and Theorem 44.3: every listed relator and every free pair has a witnessing loop of length at
  most `ℓ` from a simple unit to itself containing that unit. -/
  wit : ∀ r : List g.Letter, (r ∈ g.rels ∨ ∃ x, r = [x, g.inv1 x]) → r ≠ [] →
    ∃ (b : Fin S.m) (Z : List (Tok S.m S.Γ)), S.FitsFrom b b Z ∧ Z.length ≤ ℓ ∧ edgeStr S.lab Z = r ∧
      ∃ i : unitObj (S.o_proj b) ⟶ S.path Z, IsIsometry (DaggerKaroubi.monoidalDagger d) i
  /-- Theorem 44.3: the relators are closed under inversion. -/
  rels_inv : ∀ w ∈ g.rels, g.inv w ∈ g.rels

end SymPlGH.Decision.Loops.Cut
