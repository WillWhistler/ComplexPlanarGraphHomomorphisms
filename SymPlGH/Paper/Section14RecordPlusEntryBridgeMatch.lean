module

public import SymPlGH.Paper.Section14RecordPlusEntryBridge
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The node relation of the public and the private compressed expressions (Lemma 14.37)

A public compressed expression `c` (expanded by `X` on the program `ws`) and a private one `c'` (expanded by `Xe` on
`ws'`) **match on the sites** `src`, `forced` (`MatchAt`) when, wherever the public one expands, the private one
expands with the same words; every private position is kept from a public variable (`some i`) or added (`none`); and,
for every tuple of labels of the public variables, the public expansion vanishes where a forced value (`some c` at a
public variable) is missing, and otherwise matches the private expansion marked at its kept positions alone, at the
public values (`keptPos`, `keptVal`). Matching passes through composites and tensor products, the sites of the arms
concatenated with the private sources of the second arm shifted past the variables of the first (`MatchAt.comp`,
`MatchAt.tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram)
open scoped BigOperators Kronecker

/-! ## Lists of sites -/

section Lists

variable {d : ℕ}

/-- The kept private positions. -/
def keptPos (src : List (Option ℕ)) (ps' : List ℕ) : List ℕ :=
  (ps'.zip src).filterMap fun q => q.2.map fun _ => q.1

/-- The public values at the kept private positions. -/
def keptVals (src : List (Option ℕ)) (y : List (Fin d)) : List (Fin d) :=
  src.filterMap fun s => s.bind fun i => y[i]?

/-- **The forced values are present** in a public tuple. -/
def ForcedOK (forced : List (Option (Fin d))) (y : List (Fin d)) : Prop :=
  ∀ (i : ℕ) (c : Fin d), forced[i]? = some (some c) → y[i]? = some c

/-- The shift of the private sources of a second arm past the variables of the first. -/
def shiftSrc (k : ℕ) (src : List (Option ℕ)) : List (Option ℕ) := src.map (Option.map (· + k))

theorem keptPos_map (f : ℕ → ℕ) : ∀ (src : List (Option ℕ)) (ps' : List ℕ),
    keptPos src (ps'.map f) = (keptPos src ps').map f
  | [], ps' => by cases ps' <;> rfl
  | _ :: _, [] => rfl
  | s :: src, p :: ps' => by
      cases s <;> simp [keptPos, List.zip_cons_cons, List.filterMap_cons] <;>
        exact keptPos_map f src ps'

theorem keptPos_append {src₁ src₂ : List (Option ℕ)} {ps₁ ps₂ : List ℕ} (h : ps₁.length = src₁.length) :
    keptPos (src₁ ++ src₂) (ps₁ ++ ps₂) = keptPos src₁ ps₁ ++ keptPos src₂ ps₂ := by
  simp [keptPos, List.zip_append h]

theorem keptPos_shift (k : ℕ) : ∀ (src : List (Option ℕ)) (ps' : List ℕ),
    keptPos (shiftSrc k src) ps' = keptPos src ps'
  | [], ps' => by cases ps' <;> rfl
  | _ :: _, [] => rfl
  | s :: src, p :: ps' => by
      cases s <;> simp [keptPos, shiftSrc, List.zip_cons_cons, List.filterMap_cons] <;>
        exact keptPos_shift k src ps'

theorem keptPos_sub : ∀ (src : List (Option ℕ)) (ps' : List ℕ), ∀ p ∈ keptPos src ps', p ∈ ps'
  | [], ps', p, h => by cases ps' <;> simp [keptPos] at h
  | _ :: _, [], p, h => by simp [keptPos] at h
  | s :: src, q :: ps', p, h => by
      cases s with
      | none =>
          simp only [keptPos, List.zip_cons_cons, List.filterMap_cons, Option.map_none] at h
          exact List.mem_cons_of_mem _ (keptPos_sub src ps' p h)
      | some i =>
          simp only [keptPos, List.zip_cons_cons, List.filterMap_cons, Option.map_some] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keptPos_sub src ps' p h)

theorem keptVals_append_left {src : List (Option ℕ)} {y₁ y₂ : List (Fin d)}
    (hb : ∀ s ∈ src, ∀ i ∈ s, i < y₁.length) : keptVals src (y₁ ++ y₂) = keptVals src y₁ := by
  unfold keptVals
  refine List.filterMap_congr rfl fun s hs => ?_
  cases s with
  | none => rfl
  | some i =>
      simp only [Option.bind_some]
      exact List.getElem?_append_left (hb _ hs i rfl)

theorem keptVals_append_right {src : List (Option ℕ)} {y₁ y₂ : List (Fin d)} :
    keptVals (shiftSrc y₁.length src) (y₁ ++ y₂) = keptVals src y₂ := by
  unfold keptVals shiftSrc
  rw [List.filterMap_map]
  refine List.filterMap_congr rfl fun s _ => ?_
  cases s with
  | none => rfl
  | some i =>
      simp only [Function.comp_apply, Option.map_some, Option.bind_some]
      rw [List.getElem?_append_right (by omega)]
      congr 1
      omega

theorem length_keptVals {src : List (Option ℕ)} {ps' : List ℕ} {y : List (Fin d)} (hl : src.length = ps'.length)
    (hb : ∀ s ∈ src, ∀ i ∈ s, i < y.length) : (keptVals src y).length = (keptPos src ps').length := by
  induction src generalizing ps' with
  | nil => cases ps' <;> rfl
  | cons s src ih =>
      cases ps' with
      | nil => simp at hl
      | cons p ps' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          have ih' := ih hl (fun s' hs' => hb s' (List.mem_cons_of_mem _ hs'))
          cases s with
          | none => simpa [keptVals, keptPos, List.filterMap_cons] using ih'
          | some i =>
              have hi : i < y.length := hb _ List.mem_cons_self i rfl
              simp only [keptVals, keptPos, List.filterMap_cons, List.zip_cons_cons, Option.bind_some,
                Option.map_some, List.getElem?_eq_getElem hi, List.length_cons] at ih' ⊢
              omega

theorem forcedOK_append_iff {f₁ f₂ : List (Option (Fin d))} {y₁ y₂ : List (Fin d)} (hl : f₁.length = y₁.length) :
    ForcedOK (f₁ ++ f₂) (y₁ ++ y₂) ↔ ForcedOK f₁ y₁ ∧ ForcedOK f₂ y₂ := by
  constructor
  · intro h
    refine ⟨fun i c hi => ?_, fun i c hi => ?_⟩
    · have hlt : i < f₁.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hi
        cases hi
      have := h i c (by rw [List.getElem?_append_left hlt]; exact hi)
      rwa [List.getElem?_append_left (by omega)] at this
    · have := h (i + f₁.length) c (by
        rw [List.getElem?_append_right (by omega)]
        simpa using hi)
      rwa [List.getElem?_append_right (by omega), show i + f₁.length - y₁.length = i by omega] at this
  · rintro ⟨h₁, h₂⟩ i c hi
    by_cases hlt : i < f₁.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.getElem?_append_left (by omega)]
      exact h₁ i c hi
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [List.getElem?_append_right (by omega), show i - y₁.length = i - f₁.length by omega]
      exact h₂ _ c hi

end Lists

/-! ## The node relation -/

section Match

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (X Xe : CompressedExpansion S) (ws ws' : WordProgram)

/-- **The public and the private compressed expressions match on the sites** `src` (a public variable or an added
position at every private position) and `forced` (a forced value or none at every public variable). -/
def MatchAt (c c' : CExpr S) (src : List (Option ℕ)) (forced : List (Option (Fin d))) : Prop :=
  ∀ {u v : List (Fin n)} (E : OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (⟨u, v, E⟩, ps) →
    ∃ (E' : OExpr S u v) (ps' : List ℕ), CExpr.expandVars Xe ws' c' = some (⟨u, v, E'⟩, ps') ∧
      src.length = ps'.length ∧ forced.length = ps.length ∧ (∀ s ∈ src, ∀ i ∈ s, i < ps.length) ∧
      ∀ y : List (Fin d), y.length = ps.length →
        (¬ ForcedOK forced y → LiftZero A dim σ P mat Pi readers Θ code hr E ps y) ∧
        (ForcedOK forced y → LiftEq A dim σ P mat Pi readers Θ code hr E ps y E' (keptPos src ps') (keptVals src y))

variable {X Xe ws ws'}

theorem expandVars_comp_eq {f g : CExpr S} {u v w : List (Fin n)} {e : OExpr S u v} {e' : OExpr S v w}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf))
    (hg : CExpr.expandVars X ws g = some (⟨v, w, e'⟩, pg)) :
    CExpr.expandVars X ws (.comp f g) =
      some (⟨u, w, Expr.comp e e'⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) := by
  simp only [CExpr.expandVars, hf, hg, dite_true]
  rfl

theorem expandVars_tensor_eq {f g : CExpr S} {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    {pf pg : List ℕ} (hf : CExpr.expandVars X ws f = some (⟨u, v, e⟩, pf))
    (hg : CExpr.expandVars X ws g = some (⟨u', v', e'⟩, pg)) :
    CExpr.expandVars X ws (.tensor f g) =
      some (⟨u ++ u', v ++ v', Expr.tensor e e'⟩, pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity e))) := by
  simp only [CExpr.expandVars, hf, hg]

/-- **Matching passes through a composite**, with the sites of the arms concatenated. -/
theorem MatchAt.comp (complete : ∀ t, ∑ g, Pi t g = 1) {f g f' g' : CExpr S} {sf sg : List (Option ℕ)}
    {ff fg : List (Option (Fin d))}
    (hf : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' f f' sf ff)
    (hg : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' g g' sg fg) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.comp f g) (.comp f' g')
      (sf ++ shiftSrc ff.length sg) (ff ++ fg) := by
  intro u w E ps hE
  obtain ⟨u₀, v, w₀, e, e', pf, pg, hef, heg, hEq, rfl⟩ := expandVars_comp_inv hE
  cases hEq
  obtain ⟨ef', pf', hef', hlf, hlff, hbf, Hf⟩ := hf e pf hef
  obtain ⟨eg', pg', heg', hlg, hlfg, hbg, Hg⟩ := hg e' pg heg

  have hsf := (CExpr.expandVars_spec X ws _ hef).2
  have hsf' := (CExpr.expandVars_spec Xe ws' _ hef').2
  have hlen : (sf ++ shiftSrc ff.length sg).length = (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity ef'))).length := by
    simp [shiftSrc, hlf, hlg]
  refine ⟨_, _, expandVars_comp_eq hef' heg', hlen, by simp [hlff, hlfg], ?_, ?_⟩
  · intro s hs i hi
    rcases List.mem_append.mp hs with hs | hs
    · have := hbf s hs i hi
      simp only [List.length_append, List.length_map]
      omega
    · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      obtain ⟨j, hj, rfl⟩ := Option.mem_map.mp hi
      have := hbg s₀ hs₀ j hj
      simp only [List.length_append, List.length_map]
      omega
  · intro y hy
    obtain ⟨yf, yg, rfl, hyf⟩ : ∃ yf yg, y = yf ++ yg ∧ yf.length = pf.length :=
      ⟨y.take pf.length, y.drop pf.length, (List.take_append_drop _ _).symm, by
        simp only [List.length_take]
        simp only [List.length_append, List.length_map] at hy
        omega⟩
    have hyg : yg.length = pg.length := by
      simp only [List.length_append, List.length_map] at hy
      omega
    have hok := forcedOK_append_iff (f₁ := ff) (f₂ := fg) (y₁ := yf) (y₂ := yg) (by omega)
    have hbf'' : ∀ s ∈ sf, ∀ i ∈ s, i < yf.length := fun s hs i hi => hyf ▸ hbf s hs i hi
    have hkv : keptVals (sf ++ shiftSrc ff.length sg) (yf ++ yg) = keptVals sf yf ++ keptVals sg yg := by
      unfold keptVals
      rw [List.filterMap_append]
      have h1 := keptVals_append_left (y₂ := yg) hbf''
      have h2 := keptVals_append_right (src := sg) (y₁ := yf) (y₂ := yg)
      rw [show ff.length = yf.length by omega]
      unfold keptVals at h1 h2
      rw [h1, h2]
    have hkp : keptPos (sf ++ shiftSrc ff.length sg) (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity ef'))) =
        (keptPos sf pf').map (· + 1) ++ (keptPos sg pg').map (· + (1 + Expr.arity ef')) := by
      rw [keptPos_append (by simp [hlf]), keptPos_shift, keptPos_map, keptPos_map]
    rw [hkv, hkp]
    have hbk : ∀ p ∈ keptPos sf pf', p < Expr.arity ef' := fun p hp => hsf' p (keptPos_sub sf pf' p hp)
    have hlk : (keptVals sf yf).length = (keptPos sf pf').length := length_keptVals hlf hbf''
    refine ⟨fun hn => ?_, fun hy' => ?_⟩
    · rw [hok] at hn
      by_cases h1 : ForcedOK ff yf
      · have h2 : ¬ ForcedOK fg yg := fun h2 => hn ⟨h1, h2⟩
        exact LiftZero.comp_right complete _ hsf hyf ((Hg yg hyg).1 h2)
      · exact LiftZero.comp_left complete _ _ _ hsf hyf ((Hf yf hyf).1 h1)
    · rw [hok] at hy'
      exact LiftEq.comp complete hsf hbk hyf hlk ((Hf yf hyf).2 hy'.1) ((Hg yg hyg).2 hy'.2)

/-- **Matching passes through a tensor product**, with the sites of the arms concatenated. -/
theorem MatchAt.tensor (complete : ∀ t, ∑ g, Pi t g = 1) {f g f' g' : CExpr S} {sf sg : List (Option ℕ)}
    {ff fg : List (Option (Fin d))}
    (hf : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' f f' sf ff)
    (hg : MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' g g' sg fg) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' (.tensor f g) (.tensor f' g')
      (sf ++ shiftSrc ff.length sg) (ff ++ fg) := by
  intro u w E ps hE
  obtain ⟨u₀, v, u₁, v₁, e, e', pf, pg, hef, heg, hEq, rfl⟩ := expandVars_tensor_inv hE
  cases hEq
  obtain ⟨ef', pf', hef', hlf, hlff, hbf, Hf⟩ := hf e pf hef
  obtain ⟨eg', pg', heg', hlg, hlfg, hbg, Hg⟩ := hg e' pg heg

  have hsf := (CExpr.expandVars_spec X ws _ hef).2
  have hsf' := (CExpr.expandVars_spec Xe ws' _ hef').2
  have hlen : (sf ++ shiftSrc ff.length sg).length = (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity ef'))).length := by
    simp [shiftSrc, hlf, hlg]
  refine ⟨_, _, expandVars_tensor_eq hef' heg', hlen, by simp [hlff, hlfg], ?_, ?_⟩
  · intro s hs i hi
    rcases List.mem_append.mp hs with hs | hs
    · have := hbf s hs i hi
      simp only [List.length_append, List.length_map]
      omega
    · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      obtain ⟨j, hj, rfl⟩ := Option.mem_map.mp hi
      have := hbg s₀ hs₀ j hj
      simp only [List.length_append, List.length_map]
      omega
  · intro y hy
    obtain ⟨yf, yg, rfl, hyf⟩ : ∃ yf yg, y = yf ++ yg ∧ yf.length = pf.length :=
      ⟨y.take pf.length, y.drop pf.length, (List.take_append_drop _ _).symm, by
        simp only [List.length_take]
        simp only [List.length_append, List.length_map] at hy
        omega⟩
    have hyg : yg.length = pg.length := by
      simp only [List.length_append, List.length_map] at hy
      omega
    have hok := forcedOK_append_iff (f₁ := ff) (f₂ := fg) (y₁ := yf) (y₂ := yg) (by omega)
    have hbf'' : ∀ s ∈ sf, ∀ i ∈ s, i < yf.length := fun s hs i hi => hyf ▸ hbf s hs i hi
    have hkv : keptVals (sf ++ shiftSrc ff.length sg) (yf ++ yg) = keptVals sf yf ++ keptVals sg yg := by
      unfold keptVals
      rw [List.filterMap_append]
      have h1 := keptVals_append_left (y₂ := yg) hbf''
      have h2 := keptVals_append_right (src := sg) (y₁ := yf) (y₂ := yg)
      rw [show ff.length = yf.length by omega]
      unfold keptVals at h1 h2
      rw [h1, h2]
    have hkp : keptPos (sf ++ shiftSrc ff.length sg) (pf'.map (· + 1) ++ pg'.map (· + (1 + Expr.arity ef'))) =
        (keptPos sf pf').map (· + 1) ++ (keptPos sg pg').map (· + (1 + Expr.arity ef')) := by
      rw [keptPos_append (by simp [hlf]), keptPos_shift, keptPos_map, keptPos_map]
    rw [hkv, hkp]
    have hbk : ∀ p ∈ keptPos sf pf', p < Expr.arity ef' := fun p hp => hsf' p (keptPos_sub sf pf' p hp)
    have hlk : (keptVals sf yf).length = (keptPos sf pf').length := length_keptVals hlf hbf''
    refine ⟨fun hn => ?_, fun hy' => ?_⟩
    · rw [hok] at hn
      by_cases h1 : ForcedOK ff yf
      · have h2 : ¬ ForcedOK fg yg := fun h2 => hn ⟨h1, h2⟩
        exact LiftZero.tensor_right complete _ hsf hyf ((Hg yg hyg).1 h2)
      · exact LiftZero.tensor_left complete _ _ _ hsf hyf ((Hf yf hyf).1 h1)
    · rw [hok] at hy'
      exact LiftEq.tensor complete hsf hbk hyf hlk ((Hf yf hyf).2 hy'.1) ((Hg yg hyg).2 hy'.2)

/-- **Every table of an expression has a label in `L`.** -/
def _root_.SymPlGH.Record.Direct.CExpr.TablesIn (L : ℕ → Prop) : CExpr S → Prop
  | .table l _ _ => L l
  | .comp f g => f.TablesIn L ∧ g.TablesIn L
  | .tensor f g => f.TablesIn L ∧ g.TablesIn L
  | _ => True

/-- **An expansion with another table at labels outside `L`** expands an expression whose tables have labels in `L`
alike. -/
theorem expandVars_withTable (tbl : ℕ → (u v : SymPlGH.Record.Direct.Word) →
      Option (OExpr S (u.map X.letterOf) (v.map X.letterOf)))
    (L : ℕ → Prop) (ht : ∀ l, L l → tbl l = X.table l) :
    ∀ c : CExpr S, c.TablesIn L →
      CExpr.expandVars { X with table := tbl } ws c = CExpr.expandVars X ws c
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl
  | .table l s t, h => by
      simp only [CExpr.expandVars, ht l h]
  | .identity w, _ => rfl
  | .cup w, _ => rfl
  | .cap w, _ => rfl
  | .comp f g, h => by
      simp only [CExpr.expandVars, expandVars_withTable tbl L ht f h.1, expandVars_withTable tbl L ht g h.2]
  | .tensor f g, h => by
      simp only [CExpr.expandVars, expandVars_withTable tbl L ht f h.1, expandVars_withTable tbl L ht g h.2]

/-- The sites of an expression kept as it is: every variable kept, none forced. -/
def reflSrc (X : CompressedExpansion S) (ws : WordProgram) (c : CExpr S) : List (Option ℕ) := (List.range (CExpr.vars X ws c).length).map some

/-- No variable forced. -/
def reflForced (X : CompressedExpansion S) (ws : WordProgram) (c : CExpr S) : List (Option (Fin d)) := List.replicate (CExpr.vars X ws c).length none

theorem keptPos_reflSrc : ∀ (ps : List ℕ) (k : ℕ), keptPos ((List.range' k ps.length).map some) ps = ps
  | [], _ => rfl
  | p :: ps, k => by
      rw [List.length_cons, List.range'_succ]
      simp only [List.map_cons, keptPos, List.zip_cons_cons, List.filterMap_cons, Option.map_some]
      exact congrArg _ (keptPos_reflSrc ps (k + 1))

theorem keptVals_reflSrc : ∀ (y : List (Fin d)) (z : List (Fin d)),
    keptVals ((List.range' z.length y.length).map some) (z ++ y) = y
  | [], _ => by simp [keptVals]
  | t :: y, z => by
      rw [List.length_cons, List.range'_succ]
      simp only [List.map_cons, keptVals, List.filterMap_cons, Option.bind_some]
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
      simp only [List.getElem?_cons_zero]
      have := keptVals_reflSrc y (z ++ [t])
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.singleton_append] at this
      exact congrArg _ this

/-- **An expression expanded alike matches itself**, every variable kept. -/
theorem MatchAt.refl {c c' : CExpr S} (hc : CExpr.expandVars Xe ws' c' = CExpr.expandVars X ws c) :
    MatchAt A dim σ P mat Pi readers Θ code hr X Xe ws ws' c c' (reflSrc X ws c) (reflForced X ws c) := by
  intro u v E ps hE
  have hvars : CExpr.vars X ws c = ps := by simp [CExpr.vars, hE]
  have hsrc : reflSrc X ws c = (List.range' 0 ps.length).map some := by
    rw [reflSrc, hvars, List.range_eq_range']
  refine ⟨E, ps, hc.trans hE, by simp [hsrc], by simp [reflForced, hvars], ?_, ?_⟩
  · intro s hs i hi
    rw [hsrc] at hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    cases hi
    simpa using hj
  · intro y hy
    have hok : ForcedOK (reflForced (d := d) X ws c) y := by
      intro i c' h
      simp [reflForced, List.getElem?_replicate] at h
    refine ⟨fun hn => absurd hok hn, fun _ => ?_⟩
    rw [hsrc, keptPos_reflSrc ps 0]
    have h3 := keptVals_reflSrc y []
    simp only [List.length_nil, List.nil_append] at h3
    rw [← hy, h3]
    exact LiftEq.refl _ _ _

end Match

end SymPlGH.Paper.Section14Record
