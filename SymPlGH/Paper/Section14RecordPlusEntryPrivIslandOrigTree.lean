module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigAlg
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree

/-!
# The origins of the outputs of a tree and of its enlarged tree (Section 14.10; proof of Lemma 14.23)

A tree of a detached tree in `D⁺` and an enlarged tree of its island core **have corresponding origins** (`OrigRel`)
when they have the same top labels (`TopRel`) and, at every pair of tuples matched on the island sites and every right
lift, the framed origin of every output letter of the tree corresponds to that of the enlarged tree (`OCorr`): the
output of an occurrence, or two variables of one value, or two turn slots, with one bijection.

The relation passes through the product node (`origRel_prod`), through the bracketing of a forest (`origRel_reassoc`:
the variables and turn slots of the three trees are those of the trees, shifted), and so through forests
(`origRel_forest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Corr

variable {d : ℕ}

theorem getElem?_append_of_left {l₁ l₂ : List (Fin d)} {i : ℕ} {v : Fin d} (h : l₁[i]? = some v) :
    (l₁ ++ l₂)[i]? = some v := by
  have hi : i < l₁.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.getElem?_append_left hi, h]

theorem getElem?_append_of_right {l₁ l₂ : List (Fin d)} {i : ℕ} {v : Fin d} (h : l₂[i]? = some v) :
    (l₁ ++ l₂)[l₁.length + i]? = some v := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h]

theorem getElem?_of_eq_mid {y p z q : List (Fin d)} (hy : y = p ++ z ++ q) {a i : ℕ} (ha : a = p.length)
    {v : Fin d} (h : z[i]? = some v) : y[a + i]? = some v := by
  subst hy ha
  exact getElem?_append_of_left (getElem?_append_of_right h)

/-- **Two framed origins of the expanded side are alike** at two tuples: both outputs of occurrences, or both variables
with one value, or both turn slots, with one bijection. -/
def PSame (y y₂ : List (Fin d)) (o o₂ : FOrig) : Prop :=
  (o.1 = .occOut ∧ o₂.1 = .occOut) ∨ (∃ (i i₂ : ℕ) (v : Fin d), o.1 = .var i ∧ o₂.1 = .var i₂ ∧ y[i]? = some v ∧
    y₂[i₂]? = some v ∧ o₂.2 = o.2) ∨ ∃ (i i₂ : ℕ), o.1 = .turn i ∧ o₂.1 = .turn i₂ ∧ o₂.2 = o.2

/-- **Correspondence passes to an alike origin.** -/
theorem OCorr.of_pSame {y y₂ y' : List (Fin d)} {o o₂ o' : FOrig} (h₁ : PSame y y₂ o o₂) (h₂ : OCorr y₂ y' o₂ o') :
    OCorr y y' o o' := by
  rcases h₁ with ⟨h, h2⟩ | ⟨i, i₂, v, h1, h2, h3, h4, h5⟩ | ⟨i, i₂, h1, h2, h3⟩
  · rcases h₂ with ⟨-, g⟩ | ⟨j, i', w, g1, -⟩ | ⟨j, i', g1, -⟩
    · exact Or.inl ⟨h, g⟩
    · rw [h2] at g1; cases g1
    · rw [h2] at g1; cases g1
  · rcases h₂ with ⟨g, -⟩ | ⟨j, i', w, g1, g2, g3, g4, g5⟩ | ⟨j, i', g1, g2, g3⟩
    · rw [h2] at g; cases g
    · rw [h2] at g1
      obtain rfl := PosSrc.var.inj g1
      rw [h4] at g3
      obtain rfl := Option.some.inj g3
      exact Or.inr (Or.inl ⟨i, i', v, h1, g2, h3, g4, g5.trans h5⟩)
    · rw [h2] at g1; cases g1
  · rcases h₂ with ⟨g, -⟩ | ⟨j, i', w, g1, g2, g3, g4, g5⟩ | ⟨j, i', g1, g2, g3⟩
    · rw [h2] at g; cases g
    · rw [h2] at g1; cases g1
    · exact Or.inr (Or.inr ⟨i, i', h1, g2, g3.trans h3⟩)

/-- A framed origin is alike to itself with its variables read in two tuples with one value there. -/
theorem PSame.shift_self {y z z' : List (Fin d)} (o : FOrig) (ho : ∀ j, o.1 ≠ .inp j) (a tb a' tb' : ℕ)
    (hv : ∀ i, o.1 = .var i → ∃ v, y[i]? = some v)
    (hz : ∀ i v, y[i]? = some v → z[a + i]? = some v) (hz' : ∀ i v, y[i]? = some v → z'[a' + i]? = some v) :
    PSame z z' (FOrig.shiftVT a tb o) (FOrig.shiftVT a' tb' o) := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j => exact absurd rfl (ho j)
  | occOut => exact Or.inl ⟨rfl, rfl⟩
  | var i =>
      obtain ⟨v, hv⟩ := hv i rfl
      exact Or.inr (Or.inl ⟨a + i, a' + i, v, rfl, rfl, hz i v hv, hz' i v hv, rfl⟩)
  | turn i => exact Or.inr (Or.inr ⟨tb + i, tb' + i, rfl, rfl, rfl⟩)

end Corr

/-! ## The framed origins of a node read through its arms -/

namespace FOrig

/-- A framed origin that is not an input letter. -/
def NotInpO (o : FOrig) : Prop := ∀ j, o.1 ≠ .inp j

theorem through_notInpO {o : FOrig} (h : NotInpO o) (A : List FOrig) : through A o = o := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j => exact absurd rfl (h j)
  | _ => rfl

theorem move_notInp {o : FOrig} (h : NotInpO o) (M : ℕ → Equiv.Perm ℕ) : move M o = o := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j => exact absurd rfl (h j)
  | _ => rfl

theorem shiftInp_notInpO {o : FOrig} (h : NotInpO o) (n : ℕ) : shiftInp n o = o := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j => exact absurd rfl (h j)
  | _ => rfl

theorem notInp_shiftVT {o : FOrig} (h : NotInpO o) (a tb : ℕ) : NotInpO (shiftVT a tb o) := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j => exact absurd rfl (h j)
  | _ => intro j hj; cases hj

theorem fst_shiftVT_occOut {o : FOrig} (h : o.1 = .occOut) (a tb : ℕ) : (shiftVT a tb o).1 = .occOut := by
  obtain ⟨o, π⟩ := o
  simp only at h; subst h; rfl

theorem shiftVT_ne_occOut {o : FOrig} (h : o.1 ≠ .occOut) (a tb : ℕ) : (shiftVT a tb o).1 ≠ .occOut := by
  obtain ⟨o, π⟩ := o
  cases o with
  | occOut => exact absurd rfl h
  | _ => intro hc; cases hc

theorem shiftVT_shiftVT (a tb a' tb' : ℕ) (o : FOrig) :
    shiftVT a tb (shiftVT a' tb' o) = shiftVT (a + a') (tb + tb') o := by
  obtain ⟨o, π⟩ := o
  cases o <;> simp [shiftVT, Nat.add_assoc]

end FOrig

section Res

variable {d : ℕ}

/-- **A framed origin read through the arms of a node from an origin `x` of an arm shifted by `a`, `tb`**: either `x`
is the output of an occurrence or an input letter and the origin is the output of an occurrence, or the origin is `x`
shifted. -/
def FRes (o x : FOrig) (a tb : ℕ) : Prop :=
  ((x.1 = .occOut ∨ ∃ j, x.1 = .inp j) ∧ o.1 = .occOut) ∨
    (FOrig.NotInpO x ∧ x.1 ≠ .occOut ∧ o = FOrig.shiftVT a tb x)

theorem FRes.notInp {o x : FOrig} {a tb : ℕ} (h : FRes o x a tb) : FOrig.NotInpO o := by
  rcases h with ⟨-, h⟩ | ⟨h1, -, rfl⟩
  · intro j hj; rw [h] at hj; cases hj
  · exact FOrig.notInp_shiftVT h1 a tb

theorem FRes.trans {o x₁ x : FOrig} {a tb a' tb' : ℕ} (h₁ : FRes o x₁ a tb) (h₂ : FRes x₁ x a' tb') :
    FRes o x (a + a') (tb + tb') := by
  rcases h₂ with ⟨hx, hx₁⟩ | ⟨hn, hne, rfl⟩
  · rcases h₁ with ⟨-, ho⟩ | ⟨-, hne₁, -⟩
    · exact Or.inl ⟨hx, ho⟩
    · exact absurd hx₁ hne₁
  · rcases h₁ with ⟨hx₁, -⟩ | ⟨-, -, rfl⟩
    · rcases hx₁ with h | ⟨j, h⟩
      · exact absurd h (FOrig.shiftVT_ne_occOut hne a' tb')
      · exact absurd h (FOrig.notInp_shiftVT hn a' tb' j)
    · exact Or.inr ⟨hn, hne, FOrig.shiftVT_shiftVT a tb a' tb' x⟩

/-- **Two framed origins read from one origin of an arm are alike**, at tuples whose variables from the shifts are
those of the tuple of the arm. -/
theorem PSame.of_fRes {o o₂ x : FOrig} {a tb a₂ tb₂ : ℕ} {z y y₂ : List (Fin d)} (h : FRes o x a tb)
    (h₂ : FRes o₂ x a₂ tb₂) (hv : ∀ i, x.1 = .var i → ∃ v, z[i]? = some v)
    (hz : ∀ i v, z[i]? = some v → y[a + i]? = some v) (hz₂ : ∀ i v, z[i]? = some v → y₂[a₂ + i]? = some v) :
    PSame y y₂ o o₂ := by
  rcases h with ⟨hx, ho⟩ | ⟨hn, hne, rfl⟩
  · rcases h₂ with ⟨-, ho₂⟩ | ⟨hn, hne, -⟩
    · exact Or.inl ⟨ho, ho₂⟩
    · rcases hx with h | ⟨j, h⟩
      · exact absurd h hne
      · exact absurd h (hn j)
  · rcases h₂ with ⟨hx, -⟩ | ⟨-, -, rfl⟩
    · rcases hx with h | ⟨j, h⟩
      · exact absurd h hne
      · exact absurd h (hn j)
    · exact PSame.shift_self x hn a tb a₂ tb₂ hv hz hz₂

theorem fRes_through {o x : FOrig} {a tb : ℕ} (h : FRes o x a tb) (A : List FOrig) :
    FRes (FOrig.through A o) x a tb := by rw [FOrig.through_notInpO h.notInp]; exact h

theorem fRes_move {o x : FOrig} {a tb : ℕ} (h : FRes o x a tb) (M : ℕ → Equiv.Perm ℕ) :
    FRes (FOrig.move M o) x a tb := by rw [FOrig.move_notInp h.notInp]; exact h

theorem fRes_shiftInp {o x : FOrig} {a tb : ℕ} (h : FRes o x a tb) (n : ℕ) :
    FRes (FOrig.shiftInp n o) x a tb := by rw [FOrig.shiftInp_notInpO h.notInp]; exact h

/-- An origin `x` shifted, then read through a first factor all of whose outputs are outputs of occurrences. -/
theorem fRes_of_occ (x : FOrig) (a tb : ℕ) (W : FOrig → FOrig) (hW : ∀ j π, (W (.inp j, π)).1 = .occOut)
    (hW' : ∀ o, FOrig.NotInpO o → W o = o) : FRes (W (FOrig.shiftVT a tb x)) x a tb := by
  obtain ⟨o, π⟩ := x
  cases o with
  | inp j => exact Or.inl ⟨Or.inr ⟨j, rfl⟩, hW j π⟩
  | occOut => exact Or.inl ⟨Or.inl rfl, by rw [hW' _ (fun j h => by simp [FOrig.shiftVT] at h)]; rfl⟩
  | var i => exact Or.inr ⟨fun j h => by simp at h, fun h => by simp at h,
      hW' _ (fun j h => by simp [FOrig.shiftVT] at h)⟩
  | turn i => exact Or.inr ⟨fun j h => by simp at h, fun h => by simp at h,
      hW' _ (fun j h => by simp [FOrig.shiftVT] at h)⟩

theorem fst_through_inp_occ (A : List FOrig) (hA : ∀ o ∈ A, o.1 = .occOut) (j : ℕ) (π : Equiv.Perm ℕ) :
    (FOrig.through A (.inp j, π)).1 = .occOut := by
  simp only [FOrig.through, List.getD_eq_getElem?_getD]
  cases hj : A[j]? with
  | none => rfl
  | some x => exact hA x (List.mem_of_getElem? hj)

end Res

section Node

variable {d : ℕ} {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

theorem outFlowL_getD_norm (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i) (c : CExpr R₀.signature) (ρ : H)
    (vb tb : ℕ) (y z : List (Fin d)) (hz : (y.drop vb).take (nVars c) = z) (k : ℕ) :
    (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y).getD k FOrig.dflt =
      FOrig.shiftVT vb tb ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c 0 0 z).getD k FOrig.dflt) := by
  rw [outFlowL_norm T code act _ _ X ws letterCup hTV c ρ vb tb y, hz, FOrig.getD_map' _ (FOrig.shiftVT_dflt vb tb)]

/-- **A variable origin of a node is a variable of the node.** -/
theorem outFlowL_getD_var (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i) (c : CExpr R₀.signature) (ρ : H)
    (tb : ℕ) (z : List (Fin d)) (hz : z.length = nVars c) (k i : ℕ)
    (h : ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c 0 tb z).getD k FOrig.dflt).1 = .var i) :
    ∃ v, z[i]? = some v := by
  by_cases hk : k < (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c 0 tb z).length
  · rw [List.getD_eq_getElem _ _ hk] at h
    have := outFlowL_var_bound T code act inProgram outP X ws letterCup hTV c ρ 0 tb z _ (List.getElem_mem hk) i h
    exact ⟨z[i]'(by omega), List.getElem?_eq_getElem _⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h; cases h

/-- **The framed origins of a node `dupC` before two arms** are read from those of its arms, when `dupC` has one
variable and only outputs of occurrences. -/
theorem fRes_dupNode (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i) (dupC f g : CExpr R₀.signature)
    (hdupN : nVars dupC = 1)
    (hdupO : ∀ (ρ : H) (vb tb : ℕ) (y : List (Fin d)),
      ∀ o ∈ outFlowL T code act inProgram outP X ws letterCup tabOrig ρ dupC vb tb y, o.1 = .occOut)
    (hTf : TablesShape X ws letterCup tabOrig tabSteps f) (ρ : H) (vb tb : ℕ) (y : List (Fin d)) (k : ℕ) :
    (k < (outLettersC X ws f).length →
      FRes ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.comp dupC (.tensor f g)) vb tb y).getD k
          FOrig.dflt)
        ((outFlowL T code act inProgram outP X ws letterCup tabOrig (permLift (outP g) ρ) f 0 0
          ((y.drop (vb + 1)).take (nVars f))).getD k FOrig.dflt) (vb + 1) (tb + nTurns X ws letterCup dupC)) ∧
    ((outLettersC X ws f).length ≤ k →
      FRes ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.comp dupC (.tensor f g)) vb tb y).getD k
          FOrig.dflt)
        ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ g 0 0
          ((y.drop (vb + 1 + nVars f)).take (nVars g))).getD (k - (outLettersC X ws f).length) FOrig.dflt)
        (vb + 1 + nVars f) (tb + nTurns X ws letterCup dupC + nTurns X ws letterCup f)) := by
  have lf := length_outFlowL (code := code) (act := act) (inProgram := inProgram) (outP := outP) (T := T)
    (permLift (outP g) ρ) f (vb + 1) (tb + nTurns X ws letterCup dupC) y hTf
  simp only [outFlowL, hdupN]
  rw [FOrig.getD_map' _ (FOrig.through_dflt _)]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, lf]; exact hk), FOrig.getD_map' _ (FOrig.move_dflt _),
      outFlowL_getD_norm hTV f _ (vb + 1) _ y _ rfl k]
    exact fRes_of_occ _ _ _
      (fun o => FOrig.through (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ dupC vb tb y)
        (FOrig.move (armMove T code act inProgram outP X ws f g ρ y (vb + 1)) o))
      (fun j π => fst_through_inp_occ _ (hdupO ρ vb tb y) j _)
      (fun o ho => by rw [FOrig.move_notInp ho, FOrig.through_notInpO ho])
  · rw [FOrig.getD_appendO_right _ _ (by rw [List.length_map, lf]; exact hk), FOrig.getD_map' _ (FOrig.shiftInp_dflt _),
      List.length_map, lf, outFlowL_getD_norm hTV g _ (vb + 1 + nVars f) _ y _ rfl]
    exact fRes_of_occ _ _ _
      (fun o => FOrig.through (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ dupC vb tb y)
        (FOrig.shiftInp (inLen ws f) o))
      (fun j π => fst_through_inp_occ _ (hdupO ρ vb tb y) _ _)
      (fun o ho => by rw [FOrig.shiftInp_notInpO ho, FOrig.through_notInpO ho])

end Node

section Rel

/-- **Every table of a compressed expression has an entry** in the expansion. -/
def TabEntries {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature)
    (ws : WordProgram) : CExpr R₀.signature → Prop
  | .table l s t => ∃ en, X.table l (portWordAt ws s) (portWordAt ws t) = some en
  | .comp f g => TabEntries X ws f ∧ TabEntries X ws g
  | .tensor f g => TabEntries X ws f ∧ TabEntries X ws g
  | _ => True

/-- **The tables of an expression with an expansion have entries.** -/
theorem tabEntries_of_expandVars {L : ExactFieldPresentation} {R₀ : RecordDatum L}
    (X : CompressedExpansion R₀.signature) (ws : WordProgram) :
    ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → TabEntries X ws c
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .select _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .table l s t, _, _, h => by
      obtain ⟨e, he, -, -⟩ := LiftedLetters.expandVars_table_inv h
      exact ⟨e, he⟩
  | .comp f g, _, _, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, -, -⟩ := expandVars_comp_inv h
      exact ⟨tabEntries_of_expandVars X ws f hf, tabEntries_of_expandVars X ws g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, -, -⟩ := expandVars_tensor_inv h
      exact ⟨tabEntries_of_expandVars X ws f hf, tabEntries_of_expandVars X ws g hg⟩

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabOrig tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (fc : Fin R₀.signature.coupons → Bool) (c₁ : Fin d)

/-- **A tree and an enlarged tree have corresponding origins**: they have the same top labels, and when the links of
their tables have their shape and the tables of the enlarged tree have entries, at every pair of tuples matched on the island sites and every right lift the framed
origin of every output letter of the tree corresponds to that of the enlarged tree. -/
def OrigRel (F e : CExpr R₀.signature) : Prop :=
  TopRel T code act X X' ws ws' fc c₁ F e ∧
  (TablesShape X ws letterCup tabOrig tabSteps F → TablesShape X' ws' letterCup' tabOrig' tabSteps' e →
    TabEntries X' ws' e → ∀ (y y' : List (Fin d)), y.length = nVars F → y'.length = nVars e →
      ForcedOK (islandSites fc c₁ F e).2 y → SrcMatch (islandSites fc c₁ F e).1 y y' → ∀ ρ : H,
      ∀ k < (outLettersC X ws F).length,
        OCorr y y' ((outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ F 0 0 y).getD k
            FOrig.dflt)
          ((outFlowL T code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' tabOrig' ρ e 0 0 y').getD k
            FOrig.dflt))

variable {T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁}

variable (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i)
  (hTV' : ∀ l s t, ∀ o ∈ tabOrig' l s t, ∀ i, o ≠ .var i)

/-- The framed origins of a first arm of a tensor product at the offset `1`, read at the tuple `t :: y₁ ++ y₂`. -/
theorem outFlowL_sub (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i) (c : CExpr R₀.signature) (ρ : H)
    (vb tb : ℕ) (y z : List (Fin d)) (hz : (y.drop vb).take (nVars c) = z) (k : ℕ) :
    (outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ c vb tb y).getD k FOrig.dflt =
      FOrig.shiftVT vb tb
        ((outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ c 0 0 z).getD k FOrig.dflt) := by
  rw [outFlowL_norm T code act _ _ X ws letterCup hTV c ρ vb tb y, hz,
    FOrig.getD_map' _ (FOrig.shiftVT_dflt vb tb)]

theorem getElem?_sub_of (y z : List (Fin d)) (a : ℕ) (hz : (y.drop a).take z.length = z) (i : ℕ) (v : Fin d)
    (h : z[i]? = some v) : y[a + i]? = some v := by
  rw [← hz] at h
  exact getElem?_sub_shift y a _ i v h

include hTV hTV' in
/-- **The product node**: the equality tensor of three legs after two trees side by side, and the split of the
enlarged COPY after the two enlarged trees side by side, have corresponding origins when the two pairs have. -/
theorem origRel_prod (hactOne : ∀ t, act t 1 = 1) {Fa Fb ea eb : CExpr R₀.signature} (dupC : CExpr R₀.signature)
    (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupIn : inPC T X ws dupC = 1)
    (hdupTop : ∀ ρ : H, topCL code act (inPC T X ws) (outPC T X ws) dupC [c₁] ρ = 1)
    (l : ℕ) (pl ql : ℕ × Bool) (hdpIn : inPC T X' ws' (.table l pl ql) = 1)
    (hA : OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fa ea)
    (hB : OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fb eb) :
    OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (.comp dupC (.tensor Fa Fb)) (.comp (.table l pl ql) (.tensor ea eb)) := by
  refine ⟨topRel_prod hactOne dupC ud hdupU hfd hnd hdupN hdupIn hdupTop l pl ql hdpIn hA.1 hB.1, ?_⟩
  obtain ⟨⟨hiA, hiA', hoA, hlsa, hlfa, hbda, hrda, -⟩, HA⟩ := hA
  obtain ⟨⟨hiB, hiB', hoB, hlsb, hlfb, hbdb, hrdb, -⟩, HB⟩ := hB
  intro hTS hTS' hTE y y' hy hy' hok hsrc ρ k hk
  have hW : wrapUnits (CExpr.comp dupC (.tensor Fa Fb)) = [ud] ++ (wrapUnits Fa ++ wrapUnits Fb) := by
    simp [wrapUnits, hdupU]
  have hD : decoderUnits (CExpr.comp (.table l pl ql) (.tensor ea eb)) = [] ++ (decoderUnits ea ++ decoderUnits eb) := by
    simp [decoderUnits]
  have hR1 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin R₀.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hS : islandSites fc c₁ (CExpr.comp dupC (.tensor Fa Fb)) (CExpr.comp (.table l pl ql) (.tensor ea eb)) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ Fa ea) (islandSites fc c₁ Fb eb)) := by
    rw [islandSites_eq_U, hW, hD, islandSitesU_append _ _ _ _ _ _ hR1, hU1,
      islandSitesU_append _ _ _ _ _ _ hrda]
    rfl
  have nP : nVars (CExpr.comp dupC (.tensor Fa Fb)) = 1 + nVars Fa + nVars Fb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nQ : nVars (CExpr.comp (.table l pl ql) (.tensor ea eb)) = nVars ea + nVars eb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars_table]; omega
  rw [hS] at hok hsrc
  rw [nP] at hy
  rw [nQ] at hy'
  generalize islandSites fc c₁ Fa ea = sA at hlsa hlfa hbda HA hok hsrc
  generalize islandSites fc c₁ Fb eb = sB at hlsb hlfb hbdb HB hok hsrc
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  simp only at hlsa hlfa hbda HA hlsb hlfb hbdb HB
  obtain ⟨t, y₀, rfl⟩ : ∃ t y₀, y = t :: y₀ := by
    cases y with
    | nil => exact absurd hy (by simp; omega)
    | cons t y₀ => exact ⟨t, y₀, rfl⟩
  obtain ⟨ya, yb, rfl, hya⟩ : ∃ ya yb, y₀ = ya ++ yb ∧ ya.length = nVars Fa :=
    ⟨y₀.take (nVars Fa), y₀.drop (nVars Fa), (List.take_append_drop _ _).symm, by
      simp only [List.length_take]; simp only [List.length_cons] at hy; omega⟩
  have hyb : yb.length = nVars Fb := by simp only [List.length_cons, List.length_append] at hy; omega
  obtain ⟨ya', yb', rfl, hya'⟩ : ∃ ya' yb', y' = ya' ++ yb' ∧ ya'.length = nVars ea :=
    ⟨y'.take (nVars ea), y'.drop (nVars ea), (List.take_append_drop _ _).symm, by
      simp only [List.length_take]; omega⟩
  have hyb' : yb'.length = nVars eb := by simp only [List.length_append] at hy'; omega
  simp only [catSites, List.nil_append] at hok
  rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega)] at hok
  obtain ⟨-, hokA, hokB⟩ := hok
  rw [srcMatch_forced_cons_iff] at hsrc
  rw [srcMatch_catSites_iff (sa, fa) (sb, fb) (by simp only; omega) (by simp only; omega)
    (fun s hs i hi => by have := hbda s hs i hi; omega)] at hsrc
  obtain ⟨hsA, hsB⟩ := hsrc
  -- the lengths of the framed origins
  have lA := length_outFlowL (code := code) (act := act) (inProgram := inPC T X ws) (outP := outPC T X ws) (T := T)
    (permLift (outPC T X ws Fb) ρ) Fa 1 (0 + nTurns X ws letterCup dupC) (t :: (ya ++ yb)) hTS.2.1
  have lA' := length_outFlowL (code := code) (act := act) (inProgram := inPC T X' ws') (outP := outPC T X' ws') (T := T)
    (permLift (outPC T X' ws' eb) ρ) ea 0 (0 + nTurns X' ws' letterCup' (.table l pl ql)) (ya' ++ yb') hTS'.2.1
  have eρ : permLift (outPC T X' ws' eb) ρ = permLift (outPC T X ws Fb) ρ := by rw [outPC_eq_of_letters hoB]
  have hsubA : ((t :: (ya ++ yb)).drop 1).take (nVars Fa) = ya := by
    rw [List.drop_one, List.tail_cons, ← hya, List.take_left]
  have hsubB : ((t :: (ya ++ yb)).drop (1 + nVars Fa)).take (nVars Fb) = yb := by
    rw [Nat.add_comm, List.drop_succ_cons, ← hya, List.drop_left, ← hyb, List.take_length]
  have hsubA' : ((ya' ++ yb').drop 0).take (nVars ea) = ya' := by rw [List.drop_zero, ← hya', List.take_left]
  have hsubB' : ((ya' ++ yb').drop (0 + nVars ea)).take (nVars eb) = yb' := by
    rw [Nat.zero_add, ← hya', ← hyb', List.drop_left, List.take_length]
  simp only [outFlowL, hdupN, nVars_table]
  rw [FOrig.getD_map' _ (FOrig.through_dflt _), FOrig.getD_map' _ (FOrig.through_dflt _)]
  refine OCorr.through ?_ _ _
  simp only [outLettersC, List.length_append] at hk
  by_cases hkA : k < (outLettersC X ws Fa).length
  · rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, lA]; exact hkA),
      FOrig.getD_appendO_left _ _ (by rw [List.length_map, lA', hoA]; exact hkA),
      FOrig.getD_map' _ (FOrig.move_dflt _), FOrig.getD_map' _ (FOrig.move_dflt _)]
    refine OCorr.move ?_ _ _
    rw [outFlowL_sub hTV Fa _ 1 _ _ ya hsubA, outFlowL_sub hTV' ea _ 0 _ _ ya' hsubA', eρ]
    refine OCorr.shiftVT (HA hTS.2.1 hTS'.2.1 hTE.2.1 ya ya' hya hya' hokA hsA _ k hkA) _ _ _ _ (fun i v h => ?_)
      (fun i v h => ?_)
    · rw [Nat.add_comm, List.getElem?_cons_succ]; exact getElem?_append_of_left h
    · rw [Nat.zero_add]; exact getElem?_append_of_left h
  · have hkB : k - (outLettersC X ws Fa).length < (outLettersC X ws Fb).length := by omega
    rw [FOrig.getD_appendO_right _ _ (by rw [List.length_map, lA]; omega),
      FOrig.getD_appendO_right _ _ (by rw [List.length_map, lA', hoA]; omega),
      FOrig.getD_map' _ (FOrig.shiftInp_dflt _), FOrig.getD_map' _ (FOrig.shiftInp_dflt _),
      List.length_map, List.length_map, lA, lA', hoA]
    refine OCorr.shiftInp ?_ _ _
    rw [outFlowL_sub hTV Fb _ (1 + nVars Fa) _ _ yb hsubB, outFlowL_sub hTV' eb _ (0 + nVars ea) _ _ yb' hsubB']
    refine OCorr.shiftVT (HB hTS.2.2 hTS'.2.2 hTE.2.2 yb yb' hyb hyb' hokB hsB ρ _ hkB) _ _ _ _ (fun i v h => ?_)
      (fun i v h => ?_)
    · rw [Nat.add_assoc, Nat.add_comm 1, List.getElem?_cons_succ, ← hya]
      exact getElem?_append_of_right h
    · rw [Nat.zero_add, ← hya']
      exact getElem?_append_of_right h

omit hTV' in
include hTV in
/-- **The bracketing of a forest**: a forest of three trees nested on the right with corresponding origins to an
enlarged tree, nested on the left has corresponding origins to it (the variables and turn slots of the three trees are
those of the trees, shifted). -/
theorem origRel_reassoc (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    {FA FB FC e : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupIn : inPC T X ws dupC = 1)
    (hdupTop : ∀ ρ : H, topCL code act (inPC T X ws) (outPC T X ws) dupC [c₁] ρ = 1)
    (hdupO : ∀ (ρ : H) (vb tb : ℕ) (y : List (Fin d)), ∀ o ∈ outFlowL T code act (inPC T X ws) (outPC T X ws) X ws
      letterCup tabOrig ρ dupC vb tb y, o.1 = .occOut)
    (hvA : TreeVars T X ws FA) (hvB : TreeVars T X ws FB) (hvC : TreeVars T X ws FC)
    (h : OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e) :
    OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e := by
  refine ⟨topRel_reassoc hactOne hactMul hactComp dupC ud hdupU hfd hnd hdupN hdupIn hdupTop hvA hvB hvC h.1, ?_⟩
  obtain ⟨⟨-, hie, hoR, hlsR, hlfR, hbdR, hrdR, HR⟩, HO⟩ := h
  obtain ⟨hsa, hiFA⟩ := hvA
  obtain ⟨hsb, hiFB⟩ := hvB
  obtain ⟨hsc, hiFC⟩ := hvC
  have hR0 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin R₀.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hWL : wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      [ud] ++ (([ud] ++ (wrapUnits FA ++ wrapUnits FB)) ++ wrapUnits FC) := by simp [wrapUnits, hdupU]
  have hWR : wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      [ud] ++ (wrapUnits FA ++ ([ud] ++ (wrapUnits FB ++ wrapUnits FC))) := by simp [wrapUnits, hdupU]
  set rA := (readoutUnits fc 0 (wrapUnits FA)).length with hrA
  set rB := (readoutUnits fc 0 (wrapUnits FB)).length with hrB
  set rC := (readoutUnits fc 0 (wrapUnits FC)).length with hrC
  have hRL : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)))).length =
      rA + rB + rC := by
    rw [hWL]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
  have hRR : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))))).length =
      rA + rB + rC := by
    rw [hWR]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
  set D := decoderUnits e with hDdef
  have hlD : D.length = rA + rB + rC := by rw [← hrdR, hRR]
  set DA := D.take rA with hDA
  set DB := (D.drop rA).take rB with hDB
  set DC := (D.drop rA).drop rB with hDC
  have hlA : DA.length = rA := by simp [hDA]; omega
  have hlB : DB.length = rB := by simp [hDB]; omega
  have hDsp : D = DA ++ (DB ++ DC) := by simp [hDA, hDB, hDC]
  set sA := islandSitesU fc c₁ (wrapUnits FA) DA with hsA
  set sB := islandSitesU fc c₁ (wrapUnits FB) DB with hsB
  set sC := islandSitesU fc c₁ (wrapUnits FC) DC with hsC
  have hSL : islandSites fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e =
      catSites ([], [some c₁]) (catSites (catSites ([], [some c₁]) (catSites sA sB)) sC) := by
    rw [islandSites_eq_U, hWL, ← hDdef, show D = [] ++ (([] ++ (DA ++ DB)) ++ DC) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ (by
      simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
        length_readoutUnits_off fc _ (wrapUnits FB), List.length_nil]
      simp [readoutUnits, hfd, hlA, hlB, hrA, hrB]),
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm]
  have hSR : islandSites fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e =
      catSites ([], [some c₁]) (catSites sA (catSites ([], [some c₁]) (catSites sB sC))) := by
    rw [islandSites_eq_U, hWR, ← hDdef, show D = [] ++ (DA ++ ([] ++ (DB ++ DC))) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm,
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlB.symm]
  rw [hSR] at hlsR hlfR hbdR HR HO
  have nL : nVars (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      1 + (1 + nVars FA + nVars FB) + nVars FC := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nR : nVars (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      1 + nVars FA + (1 + nVars FB + nVars FC) := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  rw [nR] at hlfR hbdR HR HO
  rw [hSL, nL]
  have hfa : sA.2.length = nVars FA := by rw [hsA]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsa]
  have hfb : sB.2.length = nVars FB := by rw [hsB]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsb]
  have hfc : sC.2.length = nVars FC := by rw [hsC]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsc]
  have hba : ∀ s ∈ sA.1, ∀ i ∈ s, i < nVars FA := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsa] at this
  have hbb : ∀ s ∈ sB.1, ∀ i ∈ s, i < nVars FB := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsb] at this
  have hbc : ∀ s ∈ sC.1, ∀ i ∈ s, i < nVars FC := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsc] at this
  clear_value sA sB sC
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  obtain ⟨sc, fc'⟩ := sC
  simp only at hfa hfb hfc hba hbb hbc
  intro hTS hTS' hTE y y' hy hy' hok hsrc ρ k hk
  rcases y with _ | ⟨t₁, y₁⟩
  · exact absurd hy (by simp; omega)
  obtain ⟨y₂, yC, rfl, hy₂⟩ : ∃ y₂ yC, y₁ = y₂ ++ yC ∧ y₂.length = 1 + nVars FA + nVars FB :=
    ⟨y₁.take (1 + nVars FA + nVars FB), y₁.drop (1 + nVars FA + nVars FB), (List.take_append_drop _ _).symm,
      by simp at hy ⊢; omega⟩
  rcases y₂ with _ | ⟨t₂, y₃⟩
  · exact absurd hy₂ (by simp; omega)
  obtain ⟨yA, yB, rfl, hyA⟩ : ∃ yA yB, y₃ = yA ++ yB ∧ yA.length = nVars FA :=
    ⟨y₃.take (nVars FA), y₃.drop (nVars FA), (List.take_append_drop _ _).symm, by simp at hy₂ ⊢; omega⟩
  have hyB : yB.length = nVars FB := by simp at hy₂; omega
  have hyC : yC.length = nVars FC := by simp at hy hy₂; omega
  have hls : sa.length + sb.length + sc.length = nVars e := by
    rw [← hlsR]; simp [catSites, shiftSrc]; omega
  obtain ⟨yA', y₄, rfl, hyA'⟩ : ∃ yA' y₄, y' = yA' ++ y₄ ∧ yA'.length = sa.length :=
    ⟨y'.take sa.length, y'.drop sa.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨yB', yC', rfl, hyB'⟩ : ∃ yB' yC', y₄ = yB' ++ yC' ∧ yB'.length = sb.length :=
    ⟨y₄.take sb.length, y₄.drop sb.length, (List.take_append_drop _ _).symm, by simp at hy' ⊢; omega⟩
  have hyC' : yC'.length = sc.length := by simp at hy'; omega
  -- the forced labels
  simp only [catSites, List.nil_append, List.append_assoc, List.cons_append] at hok
  rw [forcedOK_cons_iff, forcedOK_cons_iff, forcedOK_append_iff (show fa.length = yA.length by omega),
    forcedOK_append_iff (show fb.length = yB.length by omega)] at hok
  obtain ⟨ht₁, ht₂, hokA, hokB, hokC⟩ := hok
  subst t₁ t₂
  -- the sources
  have hsrcL := hsrc
  rw [← List.append_assoc yA' yB' yC'] at hsrcL
  rw [srcMatch_forced_cons_iff,
    srcMatch_catSites_iff (catSites ([], [some c₁]) (catSites (sa, fa) (sb, fb))) (sc, fc')
      (y₁ := c₁ :: (yA ++ yB)) (y₁' := yA' ++ yB') (by simp [catSites, shiftSrc]; omega)
      (by simp [catSites]; omega) (by
        intro s hs i hi
        simp only [catSites, shiftSrc, List.nil_append, List.map_append, List.map_map, List.mem_append,
          List.mem_map, Function.comp] at hs
        rcases hs with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩
        · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
          have := hba s₀ hs₀ i₀ hi₀; simp; omega
        · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
          obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
          have := hbb s₀ hs₀ i₁ hi₁; simp; omega),
    srcMatch_forced_cons_iff,
    srcMatch_catSites_iff (sa, fa) (sb, fb) (by simp only; omega) (by simp only; omega)
      (fun s hs i hi => by have := hba s hs i hi; omega)] at hsrcL
  obtain ⟨⟨hsA, hsB⟩, hsC⟩ := hsrcL
  -- the bracketing on the right
  have hO := HO ⟨hTS.1, hTS.2.1.2.1, hTS.1, hTS.2.1.2.2, hTS.2.2⟩ hTS' hTE (c₁ :: (yA ++ (c₁ :: (yB ++ yC))))
    (yA' ++ (yB' ++ yC')) (by simp; omega) (by simp; omega)
    (by
      simp only [catSites, List.nil_append]
      rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega), forcedOK_forced_cons_iff,
        forcedOK_append_iff (by omega)]
      exact ⟨rfl, hokA, rfl, hokB, hokC⟩)
    (by
      rw [srcMatch_forced_cons_iff,
        srcMatch_catSites_iff (sa, fa) (catSites ([], [some c₁]) (catSites (sb, fb) (sc, fc'))) (by simp only; omega)
          (by simp only; omega) (fun s hs i hi => by have := hba s hs i hi; omega),
        srcMatch_forced_cons_iff,
        srcMatch_catSites_iff (sb, fb) (sc, fc') (by simp only; omega) (by simp only; omega)
          (fun s hs i hi => by have := hbb s hs i hi; omega)]
      exact ⟨hsA, hsB, hsC⟩) ρ k (by simp only [outLettersC, List.length_append] at hk ⊢; omega)
  refine OCorr.of_pSame ?_ hO
  clear hO HO HR
  have hTA := hTS.2.1.2.1
  have hTB := hTS.2.1.2.2
  have hTC := hTS.2.2
  have nAB : nVars (CExpr.comp dupC (.tensor FA FB)) = 1 + nVars FA + nVars FB := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nBC : nVars (CExpr.comp dupC (.tensor FB FC)) = 1 + nVars FB + nVars FC := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have eAB : ((c₁ :: (c₁ :: (yA ++ yB) ++ yC)).drop (0 + 1)).take (nVars (CExpr.comp dupC (.tensor FA FB))) =
      c₁ :: (yA ++ yB) := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, nAB, List.take_left' (by simp; omega)]
  have eC : ((c₁ :: (c₁ :: (yA ++ yB) ++ yC)).drop (0 + 1 + nVars (CExpr.comp dupC (.tensor FA FB)))).take
      (nVars FC) = yC := by
    rw [nAB, show 0 + 1 + (1 + nVars FA + nVars FB) = (c₁ :: (yA ++ yB)).length + 1 by simp; omega,
      List.drop_succ_cons, List.drop_left, List.take_of_length_le (by omega)]
  have eA : ((c₁ :: (yA ++ yB)).drop (0 + 1)).take (nVars FA) = yA := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, List.take_left' hyA]
  have eB : ((c₁ :: (yA ++ yB)).drop (0 + 1 + nVars FA)).take (nVars FB) = yB := by
    rw [show 0 + 1 + nVars FA = yA.length + 1 by omega, List.drop_succ_cons, List.drop_left,
      List.take_of_length_le (by omega)]
  have eA' : ((c₁ :: (yA ++ (c₁ :: (yB ++ yC)))).drop (0 + 1)).take (nVars FA) = yA := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, List.take_left' hyA]
  have eBC : ((c₁ :: (yA ++ (c₁ :: (yB ++ yC)))).drop (0 + 1 + nVars FA)).take
      (nVars (CExpr.comp dupC (.tensor FB FC))) = c₁ :: (yB ++ yC) := by
    rw [show 0 + 1 + nVars FA = yA.length + 1 by omega, List.drop_succ_cons, List.drop_left,
      List.take_of_length_le (by simp; omega)]
  have eB' : ((c₁ :: (yB ++ yC)).drop (0 + 1)).take (nVars FB) = yB := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, List.take_left' hyB]
  have eC' : ((c₁ :: (yB ++ yC)).drop (0 + 1 + nVars FB)).take (nVars FC) = yC := by
    rw [show 0 + 1 + nVars FB = yB.length + 1 by omega, List.drop_succ_cons, List.drop_left,
      List.take_of_length_le (by omega)]
  have eρ : permLift (outPC T X ws FB) (permLift (outPC T X ws FC) ρ) =
      permLift (outPC T X ws (.comp dupC (.tensor FB FC))) ρ := by
    rw [permLift_mul, outPC_comp, outPC_tensor]
  have L1 := fRes_dupNode hTV dupC (.comp dupC (.tensor FA FB)) FC hdupN hdupO hTS.2.1 ρ 0 0
    (c₁ :: (c₁ :: (yA ++ yB) ++ yC)) k
  have R1 := fRes_dupNode hTV dupC FA (.comp dupC (.tensor FB FC)) hdupN hdupO hTA ρ 0 0
    (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) k
  rw [eAB, eC] at L1
  rw [eA', eBC] at R1
  have hoAB : (outLettersC X ws (CExpr.comp dupC (.tensor FA FB))).length =
      (outLettersC X ws FA).length + (outLettersC X ws FB).length := by
    simp only [outLettersC, List.length_append]
  simp only [outLettersC, List.length_append] at hk
  by_cases hkA : k < (outLettersC X ws FA).length
  · have L2 := (fRes_dupNode hTV dupC FA FB hdupN hdupO hTA (permLift (outPC T X ws FC) ρ) 0 0
      (c₁ :: (yA ++ yB)) k).1 hkA
    rw [eA, eρ] at L2
    exact PSame.of_fRes ((L1.1 (by omega)).trans L2) (R1.1 hkA)
      (fun i h => outFlowL_getD_var hTV FA _ 0 yA hyA k i h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁, c₁]) (q := yB ++ yC) (by simp) (by simp) h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁]) (q := c₁ :: (yB ++ yC)) (by simp) (by simp) h)
  by_cases hkB : k < (outLettersC X ws FA).length + (outLettersC X ws FB).length
  · have L2 := (fRes_dupNode hTV dupC FA FB hdupN hdupO hTA (permLift (outPC T X ws FC) ρ) 0 0
      (c₁ :: (yA ++ yB)) k).2 (by omega)
    rw [eB] at L2
    have R2 := (fRes_dupNode hTV dupC FB FC hdupN hdupO hTB ρ 0 0 (c₁ :: (yB ++ yC))
      (k - (outLettersC X ws FA).length)).1 (by omega)
    rw [eB'] at R2
    exact PSame.of_fRes ((L1.1 (by omega)).trans L2) ((R1.2 (by omega)).trans R2)
      (fun i h => outFlowL_getD_var hTV FB _ 0 yB hyB _ i h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁, c₁] ++ yA) (q := yC) (by simp) (by simp; omega) h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁] ++ yA ++ [c₁]) (q := yC) (by simp) (by simp; omega) h)
  · have R2 := (fRes_dupNode hTV dupC FB FC hdupN hdupO hTB ρ 0 0 (c₁ :: (yB ++ yC))
      (k - (outLettersC X ws FA).length)).2 (by omega)
    rw [eC', Nat.sub_sub] at R2
    have L2 := L1.2 (by omega)
    rw [hoAB] at L2
    exact PSame.of_fRes L2 ((R1.2 (by omega)).trans R2)
      (fun i h => outFlowL_getD_var hTV FC _ 0 yC hyC _ i h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁, c₁] ++ yA ++ yB) (q := []) (by simp) (by simp; omega) h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁] ++ yA ++ [c₁] ++ yB) (q := []) (by simp) (by simp; omega) h)

omit hTV hTV' in
/-- **Accumulated forests have corresponding origins**, when every pair of trees has and the product and bracketing
steps hold. -/
theorem origRel_pubAcc (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fa ea → OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fb eb →
      OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB))) :
    ∀ (Ls : List (CExpr R₀.signature × CExpr R₀.signature)) (Facc eacc : CExpr R₀.signature),
      (∀ p ∈ Ls, OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ p.1 p.2) → OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Facc eacc →
      OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (pubAcc dupC Facc (Ls.map Prod.fst)) (privAcc dp eacc (Ls.map Prod.snd))
  | [], Facc, eacc, _, hT => hT
  | (Ft, et) :: rest, Facc, eacc, hL, hT => by
      have hTt := hL (Ft, et) List.mem_cons_self
      have hL' : ∀ p ∈ rest, OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ p.1 p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := origRel_pubAcc dupC dp hprod hassoc hvacc rest (.comp dupC (.tensor Ft Facc))
        (.comp dp (.tensor et eacc)) hL' (hprod hTt hT)
      simp only [List.map_cons, privAcc]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          simp only [List.map_cons, pubAcc] at ih ⊢
          have hVr : TreeVars T X ws (pubForest dupC q.1 (rest'.map Prod.fst)) :=
            treeVars_pubForest dupC hvacc q.1 _ (treeVars_of_topRel (hL' q List.mem_cons_self).1) fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact treeVars_of_topRel (hL' p (List.mem_cons_of_mem _ hp)).1
          show OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (.comp dupC (.tensor (pubForest dupC Ft (q.1 :: rest'.map Prod.fst)) Facc)) _
          exact hassoc hVr (treeVars_of_topRel hTt.1) (treeVars_of_topRel hT.1) ih

omit hTV hTV' in
/-- **Forests have corresponding origins**: the forest nested on the left and the enlarged forest nested on the right,
when every pair of trees has. -/
theorem origRel_forest (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fa ea → OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fb eb →
      OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB)))
    (F₁ e₁ : CExpr R₀.signature) (Ls : List (CExpr R₀.signature × CExpr R₀.signature))
    (h₁ : OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ F₁ e₁) (hL : ∀ p ∈ Ls, OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ p.1 p.2) :
    OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ (pubForest dupC F₁ (Ls.map Prod.fst)) (privAcc dp e₁ (Ls.map Prod.snd)) := by
  rw [pubForest_eq_pubAcc]
  exact origRel_pubAcc dupC dp hprod hassoc hvacc Ls F₁ e₁ hL h₁

end Rel

end SymPlGH.Paper.Section14Record
