module

public import SymPlGH.Evaluation.Odd.Chains.NativeChains
public import SymPlGH.Decision.Spaces.Pair.NativeTuples

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twisted lines of a chain datum on the native span (Section 44)

See Section 44 (the ambient arrows are the spans of the native diagrams), Theorem 44.4 (the table on the
twisted lines, each expression a single actual supported map up to scale), Theorem 43.9 and Lemma 42.3.

The twisted lines of a realized chain datum read on the native span over the native chain datum and the native
realization (`TwistLines.native`): the same lines and twisted unitaries, with the joins and bends of the realized words
of `D` (`native_joinWord`, `native_bendWord`). Every expression of the native table has an expression of the table
with the same word and the same map (`nativeExpr`, `nativeExpr_sigma`), so:

* `native_realMixed`, `native_realProj`, `native_amb`: **the products of two expressions on one native line, and the
  column projections, are realized actual maps (up to scale)** when those of the table are;
* `native_lineTuples_of`: **the tuple bound transports to the native table** at passages through its words that are
  those through the words of the table conjugated by unitaries of the passed objects;
* `native_lineTuples`: **the tuple bound at the native realized passages** of the passages of `D` with actual maps,
  from the tuple bound of the table at the realized passages.

The two tables have the same lines, words, leaves and maps of expressions, but their joins and bends are built from
the comparisons of the words of `D.native` and of `D`, equal only by induction on the words
(`ChainData.native_appendInv`); the tuple bound is therefore transported along the expressions (`nativeExpr_sigma`)
and not by unfolding.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd (Structure.Passage)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F}

namespace TwistLines

-- The match of the letters on a variable letter unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The twisted lines read on the native span**: the same automorphisms and twisted unitaries of the realized
letters. -/
def native (Tl : TwistLines D G) : TwistLines D.native (G.native act) where
  Gl := Tl.Gl
  mul := Tl.mul
  aut := Tl.aut
  aut_mul := Tl.aut_mul
  twist := Tl.twist

variable (Tl : TwistLines D G)

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native joins are the joins of the realized words of `D`.** -/
theorem native_joinWord {g g' : Tl.Gl} {a b : List Bool} (u : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a))
    (u' : lineObj F (Tl.aut g') ⟶ G.obj (D.wordObj b)) : Tl.native.joinWord u u' = Tl.joinWord u u' := by
  have e : (G.native act).map (D.native.appendIso a b).inv = G.map (D.appendIso a b).inv :=
    congrArg G.map (D.native_appendInv a b)
  unfold TwistLines.joinWord
  rw [e]
  rfl

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The native bends are the bends of the realized words of `D`.** -/
theorem native_bendWord (b : Bool) {g : Tl.Gl} {a : List Bool} (u : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj a)) :
    Tl.native.bendWord b u = Tl.bendWord b u := by
  have e1 : realCup D.native (G.native act) b = realCup D G b := by cases b <;> rfl
  have e2 : (G.native act).map ((D.native.wordObj a ◁ (ρ_ (D.native.letter (!b))).inv) ≫
      (D.native.appendIso a [!b]).inv) =
        G.map ((D.wordObj a ◁ (ρ_ (D.letter (!b))).inv) ≫ (D.appendIso a [!b]).inv) := by
    change G.map ((D.wordObj a ◁ (ρ_ (D.letter (!b))).inv) ≫ (D.native.appendInv a [!b]).1) = _
    rw [D.native_appendInv]
    rfl
  unfold TwistLines.bendWord
  rw [e1, e2]
  rfl

variable {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
  {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The expression of the table of an expression of the native table**: the same leaves, joins and bends. -/
def nativeExpr {g : Tl.Gl} (e : LineExpr (Tl.native.lineData m ll lw lst) g) : LineExpr (Tl.lineData m ll lw lst) g :=
  LineExpr.rec (T := Tl.native.lineData m ll lw lst) (motive := fun g _ => LineExpr (Tl.lineData m ll lw lst) g)
    (fun i => (LineExpr.leaf (T := Tl.lineData m ll lw lst) i : LineExpr (Tl.lineData m ll lw lst) (ll i)))
    (fun {g g'} _ _ a b =>
      (LineExpr.join (T := Tl.lineData m ll lw lst) a b : LineExpr (Tl.lineData m ll lw lst) (Tl.mul g g')))
    (fun y _ a => LineExpr.bend (T := Tl.lineData m ll lw lst) y a) e

/-- Joining two equal signed line words gives equal signed line words. -/
theorem sigma_join {g g' : Tl.Gl} {w₁ w₂ v₁ v₂ : List Bool} {u₁ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₁)}
    {u₂ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₂)} {x₁ : lineObj F (Tl.aut g') ⟶ G.obj (D.wordObj v₁)}
    {x₂ : lineObj F (Tl.aut g') ⟶ G.obj (D.wordObj v₂)}
    (h₁ : (⟨w₁, u₁⟩ : Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) = ⟨w₂, u₂⟩)
    (h₂ : (⟨v₁, x₁⟩ : Σ w, lineObj F (Tl.aut g') ⟶ G.obj (D.wordObj w)) = ⟨v₂, x₂⟩) :
    (⟨w₁ ++ v₁, Tl.joinWord u₁ x₁⟩ : Σ w, lineObj F (Tl.aut (Tl.mul g g')) ⟶ G.obj (D.wordObj w)) =
      ⟨w₂ ++ v₂, Tl.joinWord u₂ x₂⟩ := by
  cases h₁
  cases h₂
  rfl

/-- Bending equal signed line words gives equal signed line words. -/
theorem sigma_bend (y : Bool) {g : Tl.Gl} {w₁ w₂ : List Bool} {u₁ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₁)}
    {u₂ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₂)}
    (h₁ : (⟨w₁, u₁⟩ : Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) = ⟨w₂, u₂⟩) :
    (⟨y :: (w₁ ++ [!y]), Tl.bendWord y u₁⟩ : Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) =
      ⟨y :: (w₂ ++ [!y]), Tl.bendWord y u₂⟩ := by
  cases h₁
  rfl

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **An expression of the native table has the word and the map of its expression of the table.** -/
theorem nativeExpr_sigma {g : Tl.Gl} (e : LineExpr (Tl.native.lineData m ll lw lst) g) :
    (⟨(Tl.nativeExpr e).wd, (Tl.nativeExpr e).ev⟩ : Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) =
      ⟨e.wd, e.ev⟩ :=
  LineExpr.rec (T := Tl.native.lineData m ll lw lst)
    (motive := fun g e => (⟨(Tl.nativeExpr e).wd, (Tl.nativeExpr e).ev⟩ :
      Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) = ⟨e.wd, e.ev⟩)
    (fun i => (rfl : (⟨lw i, lst i⟩ : Σ w, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj w)) = ⟨lw i, lst i⟩))
    (fun a b iha ihb =>
      (Tl.sigma_join iha ihb).trans (congrArg (Sigma.mk (a.wd ++ b.wd)) (Tl.native_joinWord a.ev b.ev).symm))
    (fun y a iha =>
      (Tl.sigma_bend y iha).trans (congrArg (Sigma.mk (y :: (a.wd ++ [!y]))) (Tl.native_bendWord y a.ev).symm)) e

/-- The mixed product property transfers along equal signed line words. -/
theorem mixed_of_sigma {g : Tl.Gl} {w₁ w₂ v₁ v₂ : List Bool} {u₁ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₁)}
    {u₂ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₂)} {x₁ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj v₁)}
    {x₂ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj v₂)}
    (h₁ : (⟨w₁, u₁⟩ : Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) = ⟨w₂, u₂⟩)
    (h₂ : (⟨v₁, x₁⟩ : Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) = ⟨v₂, x₂⟩)
    (H : adj x₁ ≫ u₁ = 0 ∨ ∃ (A : D.wordObj v₁ ⟶ D.wordObj w₁) (c : ℂ), A ∈ act.actual ∧ adj x₁ ≫ u₁ = c • G.map A) :
    adj x₂ ≫ u₂ = 0 ∨ ∃ (A : D.wordObj v₂ ⟶ D.wordObj w₂) (c : ℂ), A ∈ act.actual ∧ adj x₂ ≫ u₂ = c • G.map A := by
  cases h₁
  cases h₂
  exact H

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The products of two expressions on one native line are realized actual maps up to scale** when those of the
table are (Theorem 44.4). -/
theorem native_realMixed (hmix : Tl.RealMixed (m := m) (ll := ll) (lw := lw) (lst := lst)) :
    Tl.native.RealMixed (m := m) (ll := ll) (lw := lw) (lst := lst) := by
  intro g e e'
  rcases Tl.mixed_of_sigma (Tl.nativeExpr_sigma e) (Tl.nativeExpr_sigma e')
      (hmix g (Tl.nativeExpr e) (Tl.nativeExpr e')) with h0 | ⟨A, c, hA, hAe⟩
  · exact Or.inl h0
  · exact Or.inr ⟨NativeSpan.actualMk A hA, c, hA, hAe⟩

-- The recursion of the words on a variable word unfolds only without smart unfolding.

-- The recursion of the words on a variable word unfolds only without smart unfolding.

/-- Equal signed line words have the same Gram map and the same fixing maps. -/
theorem gram_of_sigma {g : Tl.Gl} {w₁ w₂ : List Bool} {u₁ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₁)}
    {u₂ : lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w₂)}
    (h₁ : (⟨w₁, u₁⟩ : Σ w, lineObj F (Tl.aut g) ⟶ G.obj (D.wordObj w)) = ⟨w₂, u₂⟩)
    (h : lineObj F (Tl.aut g) ⟶ lineObj F (Tl.aut g)) :
    (u₁ ≫ bimMonoidalDagger.adjoint u₁ = u₂ ≫ bimMonoidalDagger.adjoint u₂) ∧ (h ≫ u₁ = u₁ ↔ h ≫ u₂ = u₂) := by
  cases h₁
  exact ⟨rfl, Iff.rfl⟩

/-- A map conjugated by identities is the map. -/
theorem id_whisker_conj {A M : BimCat F} (f : A ⊗ M ⟶ M ⊗ A) : (𝟙 A ▷ M) ≫ f ≫ (M ◁ 𝟙 A) = f := by
  rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- **The tuple of a map through a passage conjugated by a unitary of the passed objects** is the conjugated tuple. -/
theorem passTuple_iso {A₁ A₂ M L : BimCat F} (p₁ : Structure.Passage bimMonoidalDagger A₁ M)
    (p₂ : Structure.Passage bimMonoidalDagger A₂ M) (κ : A₂ ≅ A₁) (hp : p₂.map = (κ.hom ▷ M) ≫ p₁.map ≫ (M ◁ κ.inv))
    (u : L ⟶ M) :
    passTuple bimMonoidalDagger p₂ u = (κ.hom ▷ L) ≫ passTuple bimMonoidalDagger p₁ u ≫ (L ◁ κ.inv) := by
  simp only [passTuple, hp, Category.assoc]
  rw [MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.whisker_exchange]

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The tuples of a map of the table and of the same map of the native table** at passages through the words of the
two tables that agree up to unitaries of the passed objects. -/
theorem tuple_of_sigma {Γ : Type} (Xs₁ : Γ → WordPassages bimMonoidalDagger (Tl.lineData m ll lw lst))
    (Xs₂ : Γ → WordPassages bimMonoidalDagger (Tl.native.lineData m ll lw lst)) (κ : ∀ y, (Xs₂ y).obj ≅ (Xs₁ y).obj)
    (hpass : ∀ y w, ((Xs₂ y).pass w).map = ((κ y).hom ▷ _) ≫ ((Xs₁ y).pass w).map ≫ (_ ◁ (κ y).inv))
    {L : BimCat F} {w₁ w₂ : List Bool} {u₁ : L ⟶ G.obj (D.wordObj w₁)} {u₂ : L ⟶ G.obj (D.wordObj w₂)}
    (h : (⟨w₁, u₁⟩ : Σ w, L ⟶ G.obj (D.wordObj w)) = ⟨w₂, u₂⟩) (y : Γ) :
    (Xs₂ y).lineTuple (w := w₂) u₂ = ((κ y).hom ▷ L) ≫ (Xs₁ y).lineTuple (w := w₁) u₁ ≫ (L ◁ (κ y).inv) := by
  cases h
  exact passTuple_iso _ _ (κ y) (hpass y w₁) u₁

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The tuple bound transports to the native table** (Lemma 42.3 and Theorem 44.4): when the passages through the
words of the native table are those through the words of the table conjugated by unitaries of the passed objects,
the tuples of the nonzero native expressions lie in the conjugates of the list of the tuples of the table, of the
same length. -/
theorem native_lineTuples_of {Γ : Type} (Xs₁ : Γ → WordPassages bimMonoidalDagger (Tl.lineData m ll lw lst))
    (Xs₂ : Γ → WordPassages bimMonoidalDagger (Tl.native.lineData m ll lw lst)) (κ : ∀ y, (Xs₂ y).obj ≅ (Xs₁ y).obj)
    (hpass : ∀ y w, ((Xs₂ y).pass w).map = ((κ y).hom ▷ _) ≫ ((Xs₁ y).pass w).map ≫ (_ ◁ (κ y).inv))
    {n : ℕ} (htup : WordPassages.LineTuples Xs₁ n) : WordPassages.LineTuples Xs₂ n := by
  obtain ⟨l, hl, hmem⟩ := htup
  have hmem' : ∀ (g : Tl.Gl) (e : LineExpr (Tl.lineData m ll lw lst) g) (c : ℂ)
      (h : lineObj F (Tl.aut g) ⟶ lineObj F (Tl.aut g)), e.ev ≫ bimMonoidalDagger.adjoint e.ev = c • h →
      h ≫ e.ev = e.ev → bimMonoidalDagger.adjoint h = h → c ≠ 0 → WordPassages.lineKey Xs₁ e.ev c h ∈ l := hmem
  let Φ : (Σ g' : Tl.Gl, (lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g')) ×
      ∀ y, (Xs₁ y).obj ⊗ lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g') ⊗ (Xs₁ y).obj) →
      (Σ g' : Tl.Gl, (lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g')) ×
      ∀ y, (Xs₂ y).obj ⊗ lineObj F (Tl.aut g') ⟶ lineObj F (Tl.aut g') ⊗ (Xs₂ y).obj) :=
    fun k => ⟨k.1, k.2.1, fun y => ((κ y).hom ▷ _) ≫ k.2.2 y ≫ (_ ◁ (κ y).inv)⟩
  refine ⟨l.map Φ, (List.length_map ..).trans_le hl, ?_⟩
  intro g e c h hG hfix hsa hc
  have hs := Tl.nativeExpr_sigma e
  have hg := Tl.gram_of_sigma hs h
  have hmem₁ := hmem' g (Tl.nativeExpr e) c h (hg.1.trans hG) (hg.2.2 hfix) hsa hc
  have hkey : Φ (WordPassages.lineKey Xs₁ (Tl.nativeExpr e).ev c h) = WordPassages.lineKey Xs₂ e.ev c h := by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun y => ?_)))
    change ((κ y).hom ▷ _) ≫ (c⁻¹ • (Xs₁ y).lineTuple (Tl.nativeExpr e).ev) ≫ (_ ◁ (κ y).inv) =
      c⁻¹ • (Xs₂ y).lineTuple e.ev
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (c⁻¹ • ·) (Tl.tuple_of_sigma Xs₁ Xs₂ κ hpass hs y).symm
  rw [← hkey]
  exact List.mem_map_of_mem hmem₁

variable {Ξ : Type} {Xo : Ξ → C}

-- The recursion of the words on a variable word unfolds only without smart unfolding.

end TwistLines

end SymPlGH.Decision.Spaces.Pair
