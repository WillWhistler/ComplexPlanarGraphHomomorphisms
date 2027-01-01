module

public import SymPlGH.Decision.Loops.Cut.Units
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.FunLike.Fintype

/-!
# The letters, positions and chains of Theorem 44.3 and Section 44, and the vertices and edges of the loop graph

Theorem 44.3 and Section 44: the letters `W`, `Wᵛ` with their duality, the full chains with their
self-dualities, the position projections `z_c` (orthogonal with sum one), the seed `v : K → W` (an isometry,
Section 15), the passages of the chains through the letters, the commutation of the position cuts with the chains,
the embedding of the diagonal pair `z_c U Uᵛ z_c` into two chains, the full support of the letters at
both ends (Theorem 15.11), and the maps of Theorem 44.3 along the horizontal and vertical lines of
positions (`ChartLine`): all together `LetterData`.

Theorem 44.3 (vertices): two simple units are equivalent when a nonzero cut chain path joins them; the classes are
the connected components of the graph of nonzero cut chains (`LetterData.chainGraph`, `LetterData.cls`), and every
class lies under one position (`LetterData.part_cls`). Step 2 (corners of `W`): `z_c W b ≠ 0` for every simple unit
`b` (`exists_corner`), and two cut letters of the same `U` with left units under the same position and right units
in one class have left units in one class (`conn_corners`: the path `o_a U o_b B o_b' Uᵛ o_a'` is nonzero by Step 1
and lies in `T_c` by the corner exchange `CutSetting.exchPos`). Hence `z_c W z_d` induces a map `D_d → D_c`
(`LetterData.edge`).

Occurrences are the tokens of `CutSetting`; in the setting `joinSetting` with one position and one vertex a token word
fits exactly when consecutive units match, so Step 1 is `CutSetting.path_ne_zero` there.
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
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-! ### The data -/

variable (d) in
/-- **The maps along a line of positions** (Theorem 44.3). For every index `b` of the line an object
`M b` (the corner `z_t N z_s` of the algebra `N` between the target position `t = tgt b` and the source position
`s = src b`), for each sign `u` of `Y ∈ {W, Wᵛ}` its orthogonal decomposition into the sources `S u b a` (`z_t
p_a N z_s`, the summand index `a`), each embedding isometrically into the cut product `z_t Y z_m Yᵛ z_s` through
every middle position `m = mid b a f` of the line, and of full support at the source position (each source
vertex at `(l, s)` lies in the source of the corner embedding at every `i`). -/
structure ChartLine {P : Type} (U : Bool → C) (z : P → (𝟙_ C ⟶ 𝟙_ C)) (hz : ∀ c, UnitProj d (z c))
    (B A F : Type) [Fintype A] (src tgt : B → P) (mid : B → A → F → P) where
  /-- The corner `z_t N z_s` of the algebra. -/
  M : B → TargetRanges d
  /-- The sources of the corner embeddings, `z_t p_a N z_s` for `Y = U u`. -/
  S : Bool → B → A → TargetRanges d
  /-- The sources decompose the corner of the algebra, for either sign. -/
  ι : ∀ u b a, S u b a ⟶ M b
  ι_iso : ∀ u b a, IsIsometry (DaggerKaroubi.monoidalDagger d) (ι u b a)
  ι_sum : ∀ u b, ∑ a, (DaggerKaroubi.monoidalDagger d).adjoint (ι u b a) ≫ ι u b a = 𝟙 (M b)
  /-- The corner embedding: the source embeds into the cut product through every middle position of the line. -/
  e : ∀ u b a f, S u b a ⟶
    cutRng (hz (tgt b)) (hz (mid b a f)) (U u) ⊗ cutRng (hz (mid b a f)) (hz (src b)) (U (!u))
  e_iso : ∀ u b a f, IsIsometry (DaggerKaroubi.monoidalDagger d) (e u b a f)
  /-- Full support at the source position (Theorem 15.11 and Section 44). -/
  supp : ∀ u b a (p : 𝟙_ C ⟶ 𝟙_ C), UnitProj d p → p ≠ 0 → p ≫ z (src b) = p →
    ract (unitK d p) (S u b a) ≠ 0

variable (d) in
/-- **The letters, positions and chains of Section 44** with the facts from which the loop graph of Theorem 44.3
is built. -/
structure LetterData (hL hR : ℕ) where
  /-- The letters `W` (`true`) and `Wᵛ` (`false`). -/
  U : Bool → C
  /-- Section 44: `W ⊣ Wᵛ`, the cups and caps of the letters are arrows of `C`. -/
  pairW : ExactPairing (U true) (U false)
  /-- The full chains (Section 44). -/
  Γ : Type
  chain : Γ → C
  /-- Each chain is self-dual by its Frobenius pairing (Section 44). -/
  pairP : ∀ s, ExactPairing (chain s) (chain s)
  /-- The position projections `z_c` (Section 15). -/
  z : Fin hL × Fin hR → (𝟙_ C ⟶ 𝟙_ C)
  z_proj : ∀ c, UnitProj d (z c)
  z_orth : ∀ c c', c ≠ c' → z c ≫ z c' = 0
  z_sum : ∑ c, z c = 𝟙 (𝟙_ C)
  /-- The seed `v : K → W`, an isometry (Section 15). -/
  seed : 𝟙_ C ⟶ U true
  seed_iso : IsIsometry d seed
  /-- Section 15: the position cuts commute with the chains. -/
  diag : ∀ c s, lact (z c) (chain s) = ract (z c) (chain s)
  /-- The chains pass the letters (Section 15). -/
  pass : ∀ u s, ∃ f : U u ⊗ chain s ⟶ chain s ⊗ U u, IsIsometry d f
  /-- Section 44, with the maps `Ψ` into the products of the probes: the diagonal pair
  `z_c U Uᵛ z_c` embeds into two chains. -/
  pair : ∀ (c : Fin hL × Fin hR) (u : Bool), ∃ (s s' : Γ)
    (f : rng d (U u) (lact (z c) (U u)) (lact_idem (z_proj c) _) (lact_sa (z_proj c) _) ⊗
        rng d (U (!u)) (ract (z c) (U (!u))) (ract_idem (z_proj c) _) (ract_sa (z_proj c) _) ⟶
      rng d (chain s) (𝟙 _) (Category.id_comp _) (d.adjoint_id _) ⊗
        rng d (chain s') (𝟙 _) (Category.id_comp _) (d.adjoint_id _)),
    IsIsometry (DaggerKaroubi.monoidalDagger d) f
  /-- Theorem 15.11 and Section 44: `z_c U b ≠ 0` for every nonzero unit projection `b`. -/
  full_right : ∀ u c (b : 𝟙_ C ⟶ 𝟙_ C), UnitProj d b → b ≠ 0 → lact (z c) (U u) ≫ ract b (U u) ≠ 0
  /-- Theorem 15.11 and Section 44: `b U z_c ≠ 0` for every nonzero unit projection `b`. -/
  full_left : ∀ u c (b : 𝟙_ C ⟶ 𝟙_ C), UnitProj d b → b ≠ 0 → lact b (U u) ≫ ract (z c) (U u) ≠ 0
  /-- The corner embeddings along the horizontal lines:
  `z_(lr) p_i N z_(ls) → z_(lr) Y z_(ij) Yᵛ z_(ls)`, `b = (l, r, s)`. -/
  hline : ChartLine d U z z_proj (Fin hL × Fin hR × Fin hR) (Fin hL) (Fin hR) (fun b => (b.1, b.2.2))
    (fun b => (b.1, b.2.1)) (fun _ i j => (i, j))
  /-- The corner embeddings along the vertical lines:
  `z_(lr) q_j N' z_(kr) → z_(lr) Y z_(ij) Yᵛ z_(kr)`, `b = (l, k, r)`. -/
  vline : ChartLine d U z z_proj (Fin hL × Fin hL × Fin hR) (Fin hR) (Fin hL) (fun b => (b.2.1, b.2.2))
    (fun b => (b.1, b.2.2)) (fun _ j i => (i, j))

/-- The loop graph with one position and one vertex. -/
abbrev pointGraph : LoopGraph := ⟨1, 1, 1, fun _ => (0, 0), fun _ _ => 0, []⟩

/-! ### The corner exchange at a position projection -/

namespace CutSetting

variable {g : LoopGraph} (S : CutSetting g d)

/-- The letter `U` cut on the left by a unit projection. -/
abbrev posLz {zc : 𝟙_ C ⟶ 𝟙_ C} (hz : UnitProj d zc) (u : Bool) : TargetRanges d :=
  rng d (S.U u) (lact zc (S.U u)) (lact_idem hz _) (lact_sa hz _)

/-- The letter `U` cut on the right by a unit projection. -/
abbrev posRz {zc : 𝟙_ C ⟶ 𝟙_ C} (hz : UnitProj d zc) (u : Bool) : TargetRanges d :=
  rng d (S.U u) (ract zc (S.U u)) (ract_idem hz _) (ract_sa hz _)

variable {S}

/-- **The corner exchange at a position projection** (Theorem 44.3: `W o Wᵛ` lies in `T_c` after the cut `z_c
... z_c`; Section 44): two cut letters of `U` and `Uᵛ` with outer units under the
projection `z_c`, around a word of cut chains, embed in an orthogonal sum of cut chain words. -/
theorem exchPos {zc : 𝟙_ C ⟶ 𝟙_ C} (hz : UnitProj d zc) (hdiag : ∀ s, lact zc (S.chain s) = ract zc (S.chain s))
    (hpass : ∀ u s, ∃ f : S.U u ⊗ S.chain s ⟶ S.chain s ⊗ S.U u, IsIsometry d f) (u : Bool)
    (hpair : ∃ (s s' : S.Γ) (f : S.posLz hz u ⊗ S.posRz hz (!u) ⟶ S.full s ⊗ S.full s'),
      IsIsometry (DaggerKaroubi.monoidalDagger d) f)
    {a a' : Fin S.m} (ha : S.o a ≫ zc = S.o a) (ha' : S.o a' ≫ zc = S.o a') (b b' : Fin S.m)
    (V : List (Tok S.m S.Γ)) (hV : ∀ v ∈ V, S.lab v = none) :
    ∃ Ws : List (List (Tok S.m S.Γ)), (∀ W ∈ Ws, ∀ w ∈ W, S.lab w = none) ∧
      RowIso (DaggerKaroubi.monoidalDagger d)
        (S.path [.ltr a u b] ⊗ (S.path V ⊗ S.path [.ltr b' (!u) a'])) S.path Ws := by
  -- the letter, cut on the left by `zc`, passes a chain and an uncut chain word
  have passFull : ∀ s, ∃ e : S.posLz hz u ⊗ S.full s ⟶ S.full s ⊗ S.posLz hz u,
      IsIsometry (DaggerKaroubi.monoidalDagger d) e := by
    intro s
    obtain ⟨f, hf⟩ := hpass u s
    have h : (S.posLz hz u ⊗ S.full s).obj.p ≫ f = f ≫ (S.full s ⊗ S.posLz hz u).obj.p := by
      change (lact zc (S.U u) ⊗ₘ 𝟙 (S.chain s)) ≫ f = f ≫ (𝟙 (S.chain s) ⊗ₘ lact zc (S.U u))
      rw [tensorHom_id, id_tensorHom, ← lact_tensor, lact_natural, lact_tensor, hdiag, ← whiskerLeft_lact]
    exact ⟨ofUnder _ _ f h, ofUnder_iso (d := d) (S.posLz hz u ⊗ S.full s) (S.full s ⊗ S.posLz hz u) f h hf⟩
  have passUncut : ∀ w : List S.Γ, ∃ e : S.posLz hz u ⊗ S.uncut w ⟶ S.uncut w ⊗ S.posLz hz u,
      IsIsometry (DaggerKaroubi.monoidalDagger d) e := by
    intro w
    induction w with
    | nil => exact ⟨(ρ_ _).hom ≫ (λ_ _).inv, by isom⟩
    | cons s w ih =>
      obtain ⟨π, hπ⟩ := passFull s
      obtain ⟨Φ, hΦ⟩ := ih
      exact ⟨(α_ _ _ _).inv ≫ π ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ Φ ≫ (α_ _ _ _).inv, by isom⟩
  have hle1 : S.tproj (.ltr a u b) ≫ lact zc (S.U u) = S.tproj (.ltr a u b) := by
    change cutP (S.o a) (S.o b) (S.U u) ≫ lact zc (S.U u) = cutP (S.o a) (S.o b) (S.U u)
    unfold cutP
    rw [Category.assoc, ← lact_natural, ← Category.assoc, lact_comp, ha]
  have hle2 : S.tproj (.ltr b' (!u) a') ≫ ract zc (S.U (!u)) = S.tproj (.ltr b' (!u) a') := by
    change cutP (S.o b') (S.o a') (S.U (!u)) ≫ ract zc (S.U (!u)) = cutP (S.o b') (S.o a') (S.U (!u))
    unfold cutP
    rw [Category.assoc, ract_comp, ha']
  let i1 := inclLe (d := d) (X := S.U u) (p := S.tproj (.ltr a u b)) (q := lact zc (S.U u))
    (cutP_idem (S.o_proj _) (S.o_proj _) _) (cutP_sa (S.o_proj _) (S.o_proj _) _) (lact_idem hz _)
    (lact_sa hz _) hle1
  let i2 := inclLe (d := d) (X := S.U (!u)) (p := S.tproj (.ltr b' (!u) a')) (q := ract zc (S.U (!u)))
    (cutP_idem (S.o_proj _) (S.o_proj _) _) (cutP_sa (S.o_proj _) (S.o_proj _) _) (ract_idem hz _)
    (ract_sa hz _) hle2
  have hi1 : IsIsometry (DaggerKaroubi.monoidalDagger d) i1 := inclLe_iso _ _ _ _ _
  have hi2 : IsIsometry (DaggerKaroubi.monoidalDagger d) i2 := inclLe_iso _ _ _ _ _
  obtain ⟨e3, h3⟩ := S.path_incl_uncut V hV
  obtain ⟨Φ, hΦ⟩ := passUncut (S.chainsOf V)
  obtain ⟨s, s', f, hf⟩ := hpair
  obtain ⟨e4, h4⟩ := S.uncut_snoc2 (S.chainsOf V) s s'
  let E : S.path [.ltr a u b] ⊗ (S.path V ⊗ S.path [.ltr b' (!u) a']) ⟶
      S.uncut (S.chainsOf V ++ [s, s']) :=
    (i1 ▷ _) ▷ _ ≫ _ ◁ (e3 ▷ _ ≫ _ ◁ (i2 ▷ _)) ≫ (ρ_ _).hom ▷ _ ≫ _ ◁ (_ ◁ (ρ_ _).hom) ≫
      (α_ _ _ _).inv ≫ Φ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ f ≫ e4
  have hE : IsIsometry (DaggerKaroubi.monoidalDagger d) E := by isom
  exact ⟨S.cutWords (S.chainsOf V ++ [s, s']), fun W hW => (S.cutWords_spec _ W hW).2,
    (S.row_uncut _).comp hE⟩

end CutSetting

/-! ### The setting of joins -/

namespace LetterData

variable {hL hR : ℕ} (L : LetterData d hL hR) (Us : UnitSplit d)

/-- **The simple units with the letters and chains, one position and one vertex**: a token word fits exactly when
consecutive units match. -/
abbrev joinSetting : CutSetting pointGraph d where
  m := Us.m
  o := Us.o
  o_proj i := (Us.simple i).proj
  o_orth := Us.orth
  o_sum := Us.sum
  cls _ := 0
  z _ := 𝟙 _
  z_proj _ := ⟨Category.id_comp _, d.adjoint_id _⟩
  o_le _ := Category.comp_id _
  U := L.U
  Γ := L.Γ
  chain := L.chain

/-- The dualities of the letters and chains in the setting of joins. -/
def joinDuals : LetterDuals (L.joinSetting Us) := ⟨L.pairW, L.pairP⟩

/-- Every token is admissible in the join setting. -/
theorem join_ok (t : Tok Us.m L.Γ) : (L.joinSetting Us).ok t := by
  rcases t with ⟨i, w, j⟩ | ⟨i, s, j⟩
  · cases w <;> exact Subsingleton.elim (α := Fin 1) _ _
  · exact Subsingleton.elim (α := Fin 1) _ _

/-- **A nonzero map into a cut path from an object absorbing `o_a` on the left and `o_a'` on the right**: the path
fits from `a` to `a'` and its occurrences are nonzero. -/
theorem fits_of_map {A : TargetRanges d} {a a' : Fin Us.m}
    (hl : lact (unitK d (Us.o a)) A = 𝟙 A) (hr : ract (unitK d (Us.o a')) A = 𝟙 A)
    {W : List (Tok Us.m L.Γ)} {f : A ⟶ (L.joinSetting Us).path W} (hf : f ≠ 0) :
    (L.joinSetting Us).FitsFrom a a' W ∧ ∀ t ∈ W, (L.joinSetting Us).NZ t := by
  set S := L.joinSetting Us
  have hW : 𝟙 (S.path W) ≠ 0 := fun h0 => hf (by rw [← Category.comp_id f, h0, Limits.comp_zero])
  have hnz : ∀ t ∈ W, S.NZ t := fun t ht hz => hW (S.path_zero_of_mem W ht fun h => h hz)
  refine ⟨?_, hnz⟩
  -- `f` absorbs the units at both ends
  have hfl : ∀ T : TargetRanges d, ∀ φ : A ⟶ T, φ = φ ≫ lact (unitK d (Us.o a)) T := fun T φ => by
    rw [← lact_natural, hl, Category.id_comp]
  have hfr : ∀ T : TargetRanges d, ∀ φ : A ⟶ T, φ = φ ≫ ract (unitK d (Us.o a')) T := fun T φ => by
    rw [← ract_natural, hr, Category.id_comp]
  have hfit : ∃ x y, S.FitsFrom x y W := by
    by_contra hne
    exact hW (S.path_zero (fun i w j h => absurd (L.join_ok Us (.ltr i w j)) h)
      (fun i s j h => absurd (Subsingleton.elim (α := Fin 1) _ _) h) W hne)
  obtain ⟨x, y, hxy⟩ := hfit
  cases W with
  | nil =>
    -- `f : A → 𝟙` absorbs `o_a` and `o_a'`
    have e1 := hfl _ f
    have e2 := hfr _ f
    rw [lact_unit] at e1
    rw [ract_unit] at e2
    show a = a'
    by_contra hne
    apply hf
    rw [e1, e2, Category.assoc, unitK_comp]
    rw [unit_comm (Us.o a') (Us.o a), Us.orth a a' hne, unitK_zero, Limits.comp_zero]
  | cons t W' =>
    have hlu : t.lu = x := hxy.1
    -- the left unit of the path is `a`
    have hta : t.lu = a := by
      by_contra hne
      apply hf
      have e1 := hfl _ f
      have e3 : lact (unitK d (Us.o t.lu)) (S.path (t :: W')) = 𝟙 _ := S.path_cons_lact t W'
      rw [e1, ← Category.comp_id (lact (unitK d (Us.o a)) (S.path (t :: W'))), ← e3, lact_comp, unitK_comp,
        Us.orth a t.lu (Ne.symm hne), unitK_zero]
      simp [lact]
    -- the right unit of the path is `a'`
    have hyb : y = a' := by
      by_contra hne
      apply hf
      have e2 := hfr _ f
      have e3 : ract (unitK d (Us.o y)) (S.path (t :: W')) = 𝟙 _ := S.path_ract _ hxy (List.cons_ne_nil _ _)
      rw [e2, ← Category.comp_id (ract (unitK d (Us.o a')) (S.path (t :: W'))), ← e3, ract_comp, unitK_comp,
        Us.orth a' y (Ne.symm hne), unitK_zero]
      simp [ract]
    rw [← hyb, ← hta, hlu]
    exact hxy

/-! ### Positions of simple units -/

/-- Every unit lies under the corner projection of some position. -/
theorem exists_pos (i : Fin Us.m) : ∃ c, Us.o i ≫ L.z c = Us.o i :=
  exists_under_of_simple (Us.simple i) L.z_proj L.z_sum

/-- **The position of a simple unit** (Theorem 44.3): the projection `z_c` above it. -/
def pos (i : Fin Us.m) : Fin hL × Fin hR := Classical.choose (L.exists_pos Us i)

/-- Every unit lies under the corner projection of its position. -/
theorem pos_spec (i : Fin Us.m) : Us.o i ≫ L.z (L.pos Us i) = Us.o i :=
  Classical.choose_spec (L.exists_pos Us i)

/-- The unit of a unit at another position is killed by the corner projection. -/
theorem pos_zero {i : Fin Us.m} {c : Fin hL × Fin hR} (h : c ≠ L.pos Us i) : Us.o i ≫ L.z c = 0 :=
  under_zero_of_orth L.z_orth (L.pos_spec Us i) (Ne.symm h)

/-- A position whose corner projection does not kill a unit is its position. -/
theorem pos_eq_of_ne {i : Fin Us.m} {c : Fin hL × Fin hR} (h : Us.o i ≫ L.z c ≠ 0) : L.pos Us i = c := by
  by_contra hne
  exact h (L.pos_zero Us (Ne.symm hne))

/-- A position whose corner projection fixes a unit is its position. -/
theorem pos_eq {i : Fin Us.m} {c : Fin hL × Fin hR} (h : Us.o i ≫ L.z c = Us.o i) : L.pos Us i = c :=
  L.pos_eq_of_ne Us (by rw [h]; exact (Us.simple i).ne_zero)

/-- A nonzero cut chain joins units under the same position (the position cuts commute with the chains). -/
theorem pos_chain {a b : Fin Us.m} {s : L.Γ} (h : (L.joinSetting Us).NZ (.chn a s b)) :
    L.pos Us a = L.pos Us b := by
  by_contra hne
  apply ((L.joinSetting Us).nz_iff _).1 h
  change lact (Us.o a) (L.chain s) ≫ ract (Us.o b) (L.chain s) = 0
  have e : lact (Us.o a) (L.chain s) = lact (Us.o a) (L.chain s) ≫ ract (L.z (L.pos Us a)) (L.chain s) := by
    rw [← L.diag, lact_comp, L.pos_spec]
  rw [e, Category.assoc, ract_comp, unit_comm, L.pos_zero Us hne, ract_zero', Limits.comp_zero]

/-! ### The graph of nonzero cut chains and its components -/

/-- **The graph of nonzero cut chains** (Theorem 44.3): two simple units are adjacent when a nonzero cut chain
joins them. -/
def chainGraph : SimpleGraph (Fin Us.m) where
  Adj a b := a ≠ b ∧ ∃ s, (L.joinSetting Us).NZ (.chn a s b)
  symm := ⟨fun _ _ ⟨hne, s, hs⟩ => ⟨hne.symm, s, (L.joinSetting Us).nz_dual (L.joinDuals Us) hs⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The cut chain path of a walk. -/
def walkToks : ∀ {a b : Fin Us.m}, (L.chainGraph Us).Walk a b → List (Tok Us.m L.Γ)
  | _, _, .nil => []
  | a, _, .cons (v := c) h p => .chn a (Classical.choose h.2) c :: walkToks p

/-- The tokens of a chain walk are unlabelled, fit, are nonzero and have the length of the walk. -/
theorem walkToks_spec : ∀ {a b : Fin Us.m} (p : (L.chainGraph Us).Walk a b),
    (∀ t ∈ L.walkToks Us p, (L.joinSetting Us).lab t = none) ∧ (L.joinSetting Us).FitsFrom a b (L.walkToks Us p) ∧
      (∀ t ∈ L.walkToks Us p, (L.joinSetting Us).NZ t) ∧ (L.walkToks Us p).length = p.length
  | _, _, .nil => ⟨by simp [walkToks], rfl, by simp [walkToks], rfl⟩
  | a, _, .cons (v := c) h p => by
    obtain ⟨h1, h2, h3, h4⟩ := walkToks_spec p
    refine ⟨?_, ⟨rfl, L.join_ok Us _, h2⟩, ?_, by simp [walkToks, h4]⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · rfl
      · exact h1 t ht
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Classical.choose_spec h.2
      · exact h3 t ht

/-- A nonzero cut chain path joins units of one component. -/
theorem reachable_of_path : ∀ {a b : Fin Us.m} (B : List (Tok Us.m L.Γ)),
    (∀ t ∈ B, (L.joinSetting Us).lab t = none) → (L.joinSetting Us).FitsFrom a b B →
      (∀ t ∈ B, (L.joinSetting Us).NZ t) → (L.chainGraph Us).Reachable a b
  | a, b, [], _, h, _ => by
    have : a = b := h
    subst this; exact SimpleGraph.Reachable.refl _
  | a, b, t :: B, hc, ⟨hl, _, hB⟩, hn => by
    obtain ⟨i, s, j, rfl⟩ := (L.joinSetting Us).lab_eq_none (hc t List.mem_cons_self)
    have hl' : i = a := hl
    subst hl'
    have ih := reachable_of_path B (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hB
      (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    by_cases hij : i = j
    · subst hij; exact ih
    · exact (SimpleGraph.Adj.reachable (show (L.chainGraph Us).Adj i j from
        ⟨hij, s, hn _ List.mem_cons_self⟩)).trans ih

/-- **Units of one component are joined by a nonzero cut chain path through at most `m - 1` chains** (Section 44:
any two units in a class are connected by a nonzero chain path of length at most `k - 1`). -/
theorem exists_path {a b : Fin Us.m} (h : (L.chainGraph Us).Reachable a b) :
    ∃ B : List (Tok Us.m L.Γ), (∀ t ∈ B, (L.joinSetting Us).lab t = none) ∧ (L.joinSetting Us).FitsFrom a b B ∧
      (∀ t ∈ B, (L.joinSetting Us).NZ t) ∧ B.length < Us.m := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  obtain ⟨h1, h2, h3, h4⟩ := L.walkToks_spec Us p
  refine ⟨_, h1, h2, h3, ?_⟩
  rw [h4]
  simpa using hp.length_lt

/-- Units of one component are under one position. -/
theorem pos_reachable {a b : Fin Us.m} (h : (L.chainGraph Us).Reachable a b) : L.pos Us a = L.pos Us b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (L.pos_chain Us h.2.choose_spec).trans ih

/-- The number of vertices: the components of the graph of nonzero cut chains. -/
def nv : ℕ := Nat.card (L.chainGraph Us).ConnectedComponent

/-- The components, numbered. -/
def clsEquiv : (L.chainGraph Us).ConnectedComponent ≃ Fin (L.nv Us) := Finite.equivFin _

/-- **The vertex of a simple unit** (Theorem 44.3). -/
def cls (i : Fin Us.m) : Fin (L.nv Us) := L.clsEquiv Us ((L.chainGraph Us).connectedComponentMk i)

/-- A simple unit of a vertex. -/
def rep (x : Fin (L.nv Us)) : Fin Us.m := Quot.out ((L.clsEquiv Us).symm x)

/-- The class of the representative of a vertex is the vertex. -/
theorem cls_rep (x : Fin (L.nv Us)) : L.cls Us (L.rep Us x) = x := by
  unfold cls rep
  have : (L.chainGraph Us).connectedComponentMk (Quot.out ((L.clsEquiv Us).symm x)) = (L.clsEquiv Us).symm x :=
    Quot.out_eq _
  rw [this, Equiv.apply_symm_apply]

/-- Two units have the same class exactly when they are joined in the chain graph. -/
theorem cls_eq_iff {i j : Fin Us.m} : L.cls Us i = L.cls Us j ↔ (L.chainGraph Us).Reachable i j := by
  unfold cls
  rw [(L.clsEquiv Us).apply_eq_iff_eq]
  exact SimpleGraph.ConnectedComponent.eq

/-- There are at most as many classes as units. -/
theorem nv_le : L.nv Us ≤ Us.m := by
  unfold nv
  have := Nat.card_le_card_of_surjective ((L.chainGraph Us).connectedComponentMk)
    (fun c => ⟨Quot.out c, Quot.out_eq c⟩)
  simpa using this

/-- With at least one unit there is at least one class. -/
theorem nv_pos (h : 0 < Us.m) : 0 < L.nv Us := by
  unfold nv
  have : Nonempty (L.chainGraph Us).ConnectedComponent := ⟨(L.chainGraph Us).connectedComponentMk ⟨0, h⟩⟩
  exact Nat.card_pos

/-- **The position of a vertex** (Theorem 44.3: the position cuts commute with the chains, so every vertex lies
under one position). -/
def part (x : Fin (L.nv Us)) : Fin hL × Fin hR := L.pos Us (L.rep Us x)

/-- The part of the class of a unit is its position. -/
theorem part_cls (i : Fin Us.m) : L.part Us (L.cls Us i) = L.pos Us i :=
  L.pos_reachable Us ((L.cls_eq_iff Us).1 (L.cls_rep Us (L.cls Us i)))

/-! ### Corners of the letters -/

/-- The cut letter `o_a U o_b` is nonzero exactly when `o_a U o_b ≠ 0`. -/
theorem nz_ltr {a b : Fin Us.m} {w : Bool} :
    (L.joinSetting Us).NZ (.ltr a w b) ↔ lact (Us.o a) (L.U w) ≫ ract (Us.o b) (L.U w) ≠ 0 :=
  (L.joinSetting Us).nz_iff _

/-- **`z_c U b ≠ 0` at every simple unit `b`** (Theorems 44.3 and 15.11): a nonzero cut letter of `U` from a
simple unit under `c` to `b`. -/
theorem exists_corner (w : Bool) (c : Fin hL × Fin hR) (b : Fin Us.m) :
    ∃ a, L.pos Us a = c ∧ (L.joinSetting Us).NZ (.ltr a w b) := by
  have h := L.full_right w c (Us.o b) (Us.simple b).proj (Us.simple b).ne_zero
  have hs : lact (L.z c) (L.U w) = ∑ a, lact (Us.o a ≫ L.z c) (L.U w) := by
    rw [← lact_finsum, ← Preadditive.sum_comp, Us.sum, Category.id_comp]
  rw [hs, Preadditive.sum_comp] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hpa : L.pos Us a = c := L.pos_eq_of_ne Us fun h0 => ha (by rw [h0, lact_zero', Limits.zero_comp])
  refine ⟨a, hpa, (L.nz_ltr Us).2 ?_⟩
  rw [← hpa, L.pos_spec] at ha
  exact ha

/-- **`b U z_c ≠ 0` at every simple unit `b`** (Theorems 44.3 and 15.11). -/
theorem exists_corner_left (w : Bool) (a : Fin Us.m) (c : Fin hL × Fin hR) :
    ∃ b, L.pos Us b = c ∧ (L.joinSetting Us).NZ (.ltr a w b) := by
  have h := L.full_left w c (Us.o a) (Us.simple a).proj (Us.simple a).ne_zero
  have hs : ract (L.z c) (L.U w) = ∑ b, ract (Us.o b ≫ L.z c) (L.U w) := by
    rw [← ract_finsum, ← Preadditive.sum_comp, Us.sum, Category.id_comp]
  rw [hs, Preadditive.comp_sum] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hpb : L.pos Us b = c := L.pos_eq_of_ne Us fun h0 => hb (by rw [h0, ract_zero', Limits.comp_zero])
  refine ⟨b, hpb, (L.nz_ltr Us).2 ?_⟩
  rw [← hpb, L.pos_spec] at hb
  exact hb

/-- **Two corners of `U` with left units under one position and right units in one class have left units in
one class** (Theorem 44.3: if simple units `o_1`, `o_2` under `c` meet `z_c W o` for one simple unit `o` under
`d`, then `o_1 (W o Wᵛ) o_2 ≠ 0`, and `W o Wᵛ` lies in `T_c` after the cut `z_c ... z_c`, so `o_1` and `o_2`
are one vertex; if `o` and `o'` under `d` are one vertex, joined by `Y` in `T_c`, then `z_c W o Y o' Wᵛ z_c`
lies in `T_c`). -/
theorem conn_corners (τ : d.toComplexDagger.RowState (𝟙_ C)) (w : Bool) {a a' b b' : Fin Us.m} (hpos : L.pos Us a = L.pos Us a')
    (hb : (L.chainGraph Us).Reachable b b') (h : (L.joinSetting Us).NZ (.ltr a w b))
    (h' : (L.joinSetting Us).NZ (.ltr a' w b')) : (L.chainGraph Us).Reachable a a' := by
  set S := L.joinSetting Us
  obtain ⟨B, hBc, hBf, hBn, -⟩ := L.exists_path Us hb
  -- the path `o_a U o_b B o_b' Uᵛ o_a'` is nonzero (Step 1)
  have hd : S.NZ (.ltr b' (!w) a') := S.nz_dual (L.joinDuals Us) h'
  have hX : S.FitsFrom a a' ([.ltr a w b] ++ B ++ [.ltr b' (!w) a']) := by
    exact (S.fits_append _ _).2 ⟨b', (S.fits_append _ _).2 ⟨b, ⟨rfl, L.join_ok Us _, rfl⟩, hBf⟩,
      rfl, L.join_ok Us _, rfl⟩
  have hXn : ∀ t ∈ [.ltr a w b] ++ B ++ [.ltr b' (!w) a'], S.NZ t := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (rfl | ht) | rfl
    · exact h
    · exact hBn t ht
    · exact hd
  have hne := S.path_ne_zero (L.joinDuals Us) Us.o_min Us.o_ne τ _ hX hXn
  -- reassociated
  obtain ⟨e0, he0⟩ := (show ∃ e : S.path ([.ltr a w b] ++ B ++ [.ltr b' (!w) a']) ⟶
      S.path [.ltr a w b] ⊗ (S.path B ⊗ S.path [.ltr b' (!w) a']),
      IsIsometry (DaggerKaroubi.monoidalDagger d) e from by
    rw [List.append_assoc]
    exact ⟨listObjAppend S.obj [.ltr a w b] (B ++ [.ltr b' (!w) a']) ≫
      _ ◁ listObjAppend S.obj B [.ltr b' (!w) a'], by
        have h1 := listObjAppend_iso (d := DaggerKaroubi.monoidalDagger d) S.obj [.ltr a w b]
          (B ++ [.ltr b' (!w) a'])
        have h2 := listObjAppend_iso (d := DaggerKaroubi.monoidalDagger d) S.obj B [.ltr b' (!w) a']
        isom⟩)
  have hA : 𝟙 (S.path [.ltr a w b] ⊗ (S.path B ⊗ S.path [.ltr b' (!w) a'])) ≠ 0 := by
    intro h0
    apply hne
    rw [← he0, ← Category.comp_id e0, h0, Limits.comp_zero, Limits.zero_comp]
  -- the exchange at the position of `a`
  have ha : Us.o a ≫ L.z (L.pos Us a) = Us.o a := L.pos_spec Us a
  have ha' : Us.o a' ≫ L.z (L.pos Us a) = Us.o a' := by rw [hpos]; exact L.pos_spec Us a'
  obtain ⟨Ws, hWs, hR⟩ := S.exchPos (L.z_proj (L.pos Us a)) (L.diag (L.pos Us a)) L.pass w
    (L.pair (L.pos Us a) w) ha ha' b b' B hBc
  obtain ⟨W, hW, f, hf⟩ := hR.exists_ne_zero hA
  -- the object absorbs `o_a` on the left and `o_a'` on the right
  have h1 : lact (unitK d (Us.o a)) (S.path [.ltr a w b]) = 𝟙 _ := S.path_cons_lact (.ltr a w b) []
  have h2 : ract (unitK d (Us.o a')) (S.path [.ltr b' (!w) a']) = 𝟙 _ :=
    S.path_ract (a := b') (b := a') [.ltr b' (!w) a'] ⟨rfl, L.join_ok Us _, rfl⟩ (List.cons_ne_nil _ _)
  have hl : lact (unitK d (Us.o a)) (S.path [.ltr a w b] ⊗ (S.path B ⊗ S.path [.ltr b' (!w) a'])) = 𝟙 _ := by
    rw [lact_tensor, h1, id_whiskerRight]
  have hr : ract (unitK d (Us.o a')) (S.path [.ltr a w b] ⊗ (S.path B ⊗ S.path [.ltr b' (!w) a'])) = 𝟙 _ := by
    rw [ract_tensor, ract_tensor, h2, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id]
  obtain ⟨hfit, hnz⟩ := L.fits_of_map Us hl hr hf
  exact L.reachable_of_path Us W (hWs W hW) hfit hnz

end LetterData

end SymPlGH.Decision.Loops.Cut
