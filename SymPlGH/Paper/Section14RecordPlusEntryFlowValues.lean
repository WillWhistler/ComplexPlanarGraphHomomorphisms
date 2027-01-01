module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandAgree

/-!
# The values carried along the strands at a lift (Section 14.10, Lemma 14.46; Lemma 14.37)

The name of a letter changes along its run only where the run enters the first arm of a tensor product: there the
input of the first arm is moved by the top label of the second arm (`flowCL`), letter by letter at the typed letter of
each input letter at its own lift (`armMove`). Every origin of a carried position and every link of the strand graph
(`outOrigins`, `strandSteps`) is therefore framed by a bijection of the positions (`FOrig`): the product of the moves
of the first arms through which it is entered (`outFlowL`, `stepsFlowL`; their origins are those of `outOrigins` and
`strandSteps`, `fst_outFlowL`, `fst_stepsFlowL`). At every reading compatible at a right lift, each position at the
output is the framed value of its origin, and the two framed values of every link are equal (`flowValL_of_hyps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Framed origins -/

/-- **A framed origin**: an origin of a carried position with a bijection of the positions; its value is the bijection
applied to the value of the origin. -/
abbrev FOrig := PosSrc × Equiv.Perm ℕ

namespace FOrig

/-- The framed origin of no position. -/
def dflt : FOrig := (.occOut, 1)

/-- An origin with the identity. -/
def plain (o : PosSrc) : FOrig := (o, 1)

/-- A framed origin of the second factor of a composite, read through the framed outputs `inner` of the first. -/
def through (inner : List FOrig) : FOrig → FOrig
  | (.inp j, π) => ((inner.getD j dflt).1, π * (inner.getD j dflt).2)
  | o => o

/-- A framed origin of the first factor of a tensor product: its input letters moved by `M`. -/
def move (M : ℕ → Equiv.Perm ℕ) : FOrig → FOrig
  | (.inp j, π) => (.inp j, π * M j)
  | o => o

/-- A framed origin of the second factor of a tensor product, its input after that of the first. -/
def shiftInp (n : ℕ) (o : FOrig) : FOrig := (PosSrc.shiftInp n o.1, o.2)

/-- A framed origin of a table at the turn offset `tb`. -/
def shiftTurn (tb : ℕ) (o : FOrig) : FOrig := (PosSrc.shiftTurn tb o.1, o.2)

/-- **The value of a framed origin** at the tuples `y`, `t` and the input `σ`. -/
def val {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (y t : List (Fin d)) (σ : SelWord R) (o : FOrig) :
    ℕ :=
  o.2 (o.1.val y t σ)

theorem val_plain {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (y t : List (Fin d)) (σ : SelWord R)
    (o : PosSrc) : val y t σ (plain o) = o.val y t σ := rfl

theorem fst_through (inner : List FOrig) (o : FOrig) :
    (through inner o).1 = PosSrc.through (inner.map Prod.fst) o.1 := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j =>
      simp only [through, PosSrc.through, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases inner[j]? <;> rfl
  | turn _ => rfl
  | var _ => rfl
  | occOut => rfl

theorem fst_move (M : ℕ → Equiv.Perm ℕ) (o : FOrig) : (move M o).1 = o.1 := by
  obtain ⟨o, π⟩ := o
  cases o <;> rfl

theorem getD_map {α : Type} (F : α → FOrig) (dflt' : α) (hF : F dflt' = dflt) (l : List α) (k : ℕ) :
    (l.map F).getD k dflt = F (l.getD k dflt') := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hF]

end FOrig

theorem map_filter_map_comm {α β γ δ : Type} (L : List α) (Φ : α → β) (π : β → γ) (π₀ : α → δ) (Ψ : δ → γ)
    (P : γ → Prop) [DecidablePred P] (h : ∀ a, π (Φ a) = Ψ (π₀ a)) :
    ((L.map Φ).filter (fun b => P (π b))).map π = ((L.map π₀).map Ψ).filter P := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.map_cons, List.filter_cons, h a]
      split_ifs <;> simp [ih, h a]

/-! ## The framed origins and links -/

section Framed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **The move of an input letter of the first arm of a tensor product** `f ⊗ g` at the right lift `ρ` (`flowCL`):
the top label of the second arm, read from the tuple of its variables, on the sort of the typed letter of the input
letter `j` of `f` at its own lift, starting at the left lift of the input of `f`. -/
def armMove (f g : CExpr R₀.signature) (ρ : H) (y : List (Fin d)) (vb j : ℕ) : Equiv.Perm ℕ :=
  moveAtOpt (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
    (T.word (inLettersC X ws f) (permLift (inProgram f) (permLift (outP g) ρ)))[j]?

/-- **The framed origins of the carried positions at the output** of a compressed expression at a right lift, whose
variables start at `vb` and whose turn slots start at `tb`, read at the text tuple `y`. -/
def outFlowL : H → CExpr R₀.signature → ℕ → ℕ → List (Fin d) → List FOrig
  | _, .occ k, _, _, _ => List.replicate (R₀.signature.output k).length FOrig.dflt
  | _, .read _, vb, _, _ => [FOrig.plain (.var vb)]
  | _, .select ls, vb, _, _ => (List.range ls.length).map fun j => FOrig.plain (.var (vb + j))
  | _, .identity q, _, _, _ => (List.range (portWordAt ws q).length).map fun j => FOrig.plain (.inp j)
  | _, .cup q, _, tb, _ => (List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map
      fun i => FOrig.plain (.turn (tb + i))
  | _, .cap _, _, _, _ => []
  | _, .table l s t, _, tb, _ => (tabOrig l s t).map fun o => FOrig.plain (PosSrc.shiftTurn tb o)
  | ρ, .comp f g, vb, tb, y => (outFlowL ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y).map
      (FOrig.through (outFlowL ρ f vb tb y))
  | ρ, .tensor f g, vb, tb, y =>
      (outFlowL (permLift (outP g) ρ) f vb tb y).map (FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb)) ++
        (outFlowL ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y).map (FOrig.shiftInp (inLen ws f))

/-- **The framed links of a compressed expression** at a right lift: the links of `strandSteps`, each end framed;
a link `((a, α), (b, β))` asks `α (val a) = β (val b)`. -/
def stepsFlowL : H → CExpr R₀.signature → ℕ → ℕ → List (Fin d) → List (FOrig × FOrig)
  | _, .occ _, _, _, _ => []
  | _, .read _, vb, _, _ => [(FOrig.plain (.var vb), FOrig.plain (.inp 0))]
  | _, .select ls, vb, _, _ => (List.range ls.length).map fun j => (FOrig.plain (.var (vb + j)), FOrig.plain (.inp j))
  | _, .identity _, _, _, _ => []
  | _, .cup q, _, tb, _ => (turnDiagPairs (portWordAt ws q).length tb).map fun p => (FOrig.plain p.1, FOrig.plain p.2)
  | _, .cap q, _, tb, _ => if turnCoords X letterCup ws (.cap q) = [] then [] else
      ((List.range ((portWordAt ws q).length + (portWordAt ws q).length)).map
        (fun i => ((.turn (tb + i) : PosSrc), (.inp i : PosSrc))) ++ turnDiagPairs (portWordAt ws q).length tb).map
        fun p => (FOrig.plain p.1, FOrig.plain p.2)
  | _, .table l s t, _, tb, _ => (tabSteps l s t).map fun p =>
      (FOrig.plain (PosSrc.shiftTurn tb p.1), FOrig.plain (PosSrc.shiftTurn tb p.2))
  | ρ, .comp f g, vb, tb, y => if occReadNode carries f g then [] else
      stepsFlowL ρ f vb tb y ++ ((stepsFlowL ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y).map (fun p =>
        (FOrig.through (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y) p.1,
          FOrig.through (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y) p.2))).filter
          fun p => p.1.1 ≠ .occOut ∧ p.2.1 ≠ .occOut
  | ρ, .tensor f g, vb, tb, y =>
      (stepsFlowL (permLift (outP g) ρ) f vb tb y).map (fun p =>
        (FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb) p.1,
          FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb) p.2)) ++
      (stepsFlowL ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y).map fun p =>
        (FOrig.shiftInp (inLen ws f) p.1, FOrig.shiftInp (inLen ws f) p.2)

/-- **The origins of the framed outputs are the origins of the carried positions.** -/
theorem fst_outFlowL : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y : List (Fin d)),
    (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y).map Prod.fst =
      outOrigins X ws letterCup tabOrig c vb tb
  | _, .occ k, _, _, _ => by simp [outFlowL, outOrigins, FOrig.dflt]
  | _, .read _, _, _, _ => rfl
  | _, .select _, _, _, _ => by simp [outFlowL, outOrigins, FOrig.plain]
  | _, .identity _, _, _, _ => by simp [outFlowL, outOrigins, FOrig.plain]
  | _, .cup _, _, _, _ => by simp [outFlowL, outOrigins, FOrig.plain]
  | _, .cap _, _, _, _ => rfl
  | _, .table _ _ _, _, _, _ => by simp [outFlowL, outOrigins, FOrig.plain, Function.comp_def]
  | ρ, .comp f g, vb, tb, y => by
      simp only [outFlowL, outOrigins, List.map_map]
      rw [← fst_outFlowL ρ g, ← fst_outFlowL ρ f vb tb y, List.map_map]
      exact List.map_congr_left fun o _ => FOrig.fst_through _ o
  | ρ, .tensor f g, vb, tb, y => by
      simp only [outFlowL, outOrigins, List.map_append, List.map_map]
      rw [← fst_outFlowL _ f vb tb y, ← fst_outFlowL ρ g _ _ y, List.map_map]
      congr 1
      exact List.map_congr_left fun o _ => FOrig.fst_move _ o

/-- **The ends of the framed links are the links of the strand graph.** -/
theorem fst_stepsFlowL : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y : List (Fin d)),
    (stepsFlowL T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ c vb tb y).map (fun p => (p.1.1, p.2.1)) =
      strandSteps X ws letterCup carries tabOrig tabSteps c vb tb
  | _, .occ _, _, _, _ => rfl
  | _, .read _, _, _, _ => rfl
  | _, .select _, _, _, _ => by simp [stepsFlowL, strandSteps, FOrig.plain]
  | _, .identity _, _, _, _ => rfl
  | _, .cup _, _, _, _ => by simp [stepsFlowL, strandSteps, FOrig.plain, Function.comp_def]
  | _, .cap q, _, _, _ => by
      by_cases h0 : turnCoords X letterCup ws (.cap q) = []
      · simp [stepsFlowL, strandSteps, h0]
      · simp [stepsFlowL, strandSteps, h0, FOrig.plain, Function.comp_def]
  | _, .table _ _ _, _, _, _ => by simp [stepsFlowL, strandSteps, FOrig.plain]
  | ρ, .comp f g, vb, tb, y => by
      by_cases hor : occReadNode carries f g = true
      · simp [stepsFlowL, strandSteps, hor]
      · simp only [stepsFlowL, strandSteps, hor, Bool.false_eq_true, ite_false, List.map_append]
        rw [fst_stepsFlowL ρ f vb tb y, ← fst_stepsFlowL ρ g _ _ y, ← fst_outFlowL T code act inProgram outP X ws letterCup
          tabOrig ρ f vb tb y]
        congr 1
        exact map_filter_map_comm (P := fun q : PosSrc × PosSrc => q.1 ≠ .occOut ∧ q.2 ≠ .occOut) _ _
          (fun p : FOrig × FOrig => (p.1.1, p.2.1)) (fun p : FOrig × FOrig => (p.1.1, p.2.1))
          (fun q => (PosSrc.through (List.map Prod.fst (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y))
            q.1, PosSrc.through (List.map Prod.fst (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y))
            q.2)) (fun p => by simp only [FOrig.fst_through])
  | ρ, .tensor f g, vb, tb, y => by
      simp only [stepsFlowL, strandSteps, List.map_append]
      rw [← fst_stepsFlowL (permLift (outP g) ρ) f vb tb y, ← fst_stepsFlowL ρ g _ _ y]
      simp only [List.map_map]
      congr 1 <;> exact List.map_congr_left fun p _ => by simp [Function.comp_def, FOrig.fst_move, FOrig.shiftInp]

end Framed

/-! ## The values at a reading compatible at a lift -/

section Values

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (occVal : ℕ → Fin d)

/-- The carried positions at the output of a node whose variables start at `vb` and whose turn slots start at `tb`,
read from the whole tuples. -/
def flowAt (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount) :
    TSel R₀.readerCount :=
  T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y.drop vb).take (nVars c))
    ((t.drop tb).take (nTurns X ws letterCup c)) σ

/-- **The values along the strands at a reading at a right lift**: the output carries the letters of the output, every
position at the output whose origin is not the output of an occurrence is the value of its framed origin, and the two
framed values of every link are equal. -/
def FlowValL (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount) : Prop :=
  TSel.letters (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ) =
      outLettersC X ws c ∧
    (∀ k < (outLettersC X ws c).length,
      ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y).getD k FOrig.dflt).1 ≠ .occOut →
      R₀.posOf (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ) k =
        FOrig.val (R := R₀) y t σ ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y).getD k FOrig.dflt)) ∧
    ∀ p ∈ stepsFlowL T code act inProgram outP X ws letterCup carries tabOrig tabSteps ρ c vb tb y,
      FOrig.val (R := R₀) y t σ p.1 = FOrig.val (R := R₀) y t σ p.2

/-- **The values of a table at every lift**: its links have their shape, and at a reading of the table compatible at a
right lift it carries the letters of its target, every position at its output whose origin is not the output of an
occurrence is the value of its origin, and the two origins of every link have one value. -/
def TableValL (l : ℕ) (s t : ℕ × Bool) : Prop :=
  TableShape X ws letterCup tabOrig tabSteps l s t ∧
    ∀ (ρ : H) (τ : List (Fin d)) (σ : TSel R₀.readerCount),
      TSel.letters σ = (portWordAt ws s).map X.letterOf → τ.length = nTurns X ws letterCup (.table l s t) →
      tabC l s t ρ τ σ →
      TSel.letters (tabF l s t ρ τ σ) = (portWordAt ws t).map X.letterOf ∧
        (∀ k < (portWordAt ws t).length, (tabOrig l s t).getD k .occOut ≠ .occOut →
          R₀.posOf (tabF l s t ρ τ σ) k = PosSrc.val (R := R₀) [] τ σ ((tabOrig l s t).getD k .occOut)) ∧
        ∀ p ∈ tabSteps l s t, PosSrc.val (R := R₀) [] τ σ p.1 = PosSrc.val (R := R₀) [] τ σ p.2

/-- **The tables of a compressed expression have their values at every lift.** -/
def TablesValL : CExpr R₀.signature → Prop
  | .table l s t => TableValL X ws letterCup tabC tabF tabOrig tabSteps l s t
  | .comp f g => TablesValL f ∧ TablesValL g
  | .tensor f g => TablesValL f ∧ TablesValL g
  | _ => True

theorem tablesShape_of_tablesValL : ∀ c : CExpr R₀.signature,
    TablesValL X ws letterCup tabC tabF tabOrig tabSteps c → TablesShape X ws letterCup tabOrig tabSteps c
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial
  | .table _ _ _, h => h.1
  | .comp f g, h => ⟨tablesShape_of_tablesValL f h.1, tablesShape_of_tablesValL g h.2⟩
  | .tensor f g, h => ⟨tablesShape_of_tablesValL f h.1, tablesShape_of_tablesValL g h.2⟩

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps occVal}

theorem length_outFlowL (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y : List (Fin d))
    (hT : TablesShape X ws letterCup tabOrig tabSteps c) :
    (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y).length = (outLettersC X ws c).length := by
  rw [← length_outOrigins_shape X ws letterCup tabOrig tabSteps c vb tb hT,
    ← fst_outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y, List.length_map]

theorem fst_getD_outFlowL (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y : List (Fin d)) (k : ℕ) :
    ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y).getD k FOrig.dflt).1 =
      (outOrigins X ws letterCup tabOrig c vb tb).getD k .occOut := by
  rw [← fst_outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y)[k]? <;> rfl

theorem flowValL_identity (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.identity q) vb
      tb y t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.identity q) vb tb
      y t σ := by
  refine ⟨h.1, fun k hk _ => ?_, fun p hp => by simp [stepsFlowL] at hp⟩
  simp only [outLettersC, List.length_map] at hk
  have ho : (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.identity q) vb tb y).getD k FOrig.dflt =
      FOrig.plain (.inp k) := by
    simp [outFlowL, List.getD_eq_getElem?_getD, hk]
  rw [ho]
  rfl

theorem flowValL_occ (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (k : Fin R₀.signature.coupons) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.occ k) vb tb y
      t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.occ k) vb tb
      y t σ := by
  refine ⟨couponLettersL ρ k _ σ h.1, fun j _ hne => absurd ?_ hne, fun p hp => by simp [stepsFlowL] at hp⟩
  simp only [outFlowL, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem flowValL_read (ρ : H) (a : Fin R₀.letters) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.read a) vb tb y
      t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.read a) vb tb
      y t σ := by
  have hn : nVars (CExpr.read (S := R₀.signature) a) = 1 := rfl
  have hvb : vb < y.length := by have := h.2.1; rw [hn] at this; omega
  have hY : (y.drop vb).take (nVars (CExpr.read (S := R₀.signature) a)) = [y[vb]] := by
    rw [hn, List.drop_eq_getElem_cons hvb]
    rfl
  have hsv : slotVal y vb = (y[vb]).val := by simp [slotVal, List.getElem?_eq_getElem hvb]
  have hlt : (y[vb]).val < R₀.readerCount a := by
    have := h.2.2.1 0 a rfl
    rw [Nat.add_zero, hsv] at this
    exact this
  have hc := h.2.2.2.2.2
  rw [hY] at hc
  simp only [LiftedLetters.StrandCompatibleCL, List.head?_cons] at hc
  have hF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.read a) vb tb y t σ =
      [⟨a, ⟨(y[vb]).val, hlt⟩⟩] := by
    unfold flowAt
    rw [hY]
    simp only [LiftedLetters.flowCL, readsSel, hlt, ↓reduceDIte, Option.map_some, Option.getD_some]
  refine ⟨by rw [hF]; rfl, fun k hk _ => ?_, fun p hp => ?_⟩
  · simp only [outLettersC, List.length_singleton, Nat.lt_one_iff] at hk
    subst hk
    show R₀.posOf _ 0 = FOrig.val y t σ (FOrig.plain (.var vb))
    rw [hF, FOrig.val_plain]
    show _ = slotVal y vb
    rw [hsv]
    rfl
  · simp only [stepsFlowL, List.mem_singleton] at hp
    subst hp
    show slotVal y vb = R₀.posOf σ 0
    rw [posOf_eq_pos, hc, hsv]

theorem flowValL_select (ρ : H) (ls : List (Fin R₀.letters)) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.select ls) vb
      tb y t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.select ls) vb
      tb y t σ := by
  have nv : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have hlen : σ.length = ls.length := by
    have := congrArg List.length h.1
    simpa [inLettersC] using this
  have hc := h.2.2.2.2.2
  simp only [LiftedLetters.StrandCompatibleCL] at hc
  cases hrl : readsSel (readers := R₀.readerCount) ls
      ((y.drop vb).take (nVars (CExpr.select (S := R₀.signature) ls))) with
  | none => simp only [hrl] at hc
  | some tw =>
      simp only [hrl] at hc
      have hp : ∀ j < ls.length, tw.pos j = slotVal y (vb + j) := fun j hj => by
        rw [pos_of_readsSel _ _ tw hrl j hj, slotPos_eq_slotVal, slotVal_loc y vb _ (by rw [nv]; exact hj)]
      have hF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls) vb tb y t σ = tw := by
        unfold flowAt
        simp only [LiftedLetters.flowCL, hrl, Option.map_some, Option.getD_some]
        rw [List.drop_eq_nil_of_le (le_of_eq hlen), List.append_nil]
      have ho : ∀ j < ls.length, (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.select ls) vb tb y).getD j
          FOrig.dflt = FOrig.plain (.var (vb + j)) := by
        intro j hj
        simp [outFlowL, List.getD_eq_getElem?_getD, hj]
      refine ⟨by rw [hF, letters_of_readsSel _ _ tw hrl]; rfl, fun j hj _ => ?_, fun p hp' => ?_⟩
      · simp only [outLettersC] at hj
        rw [ho j hj, hF, FOrig.val_plain, posOf_eq_pos, hp j hj]
        rfl
      · simp only [stepsFlowL, List.mem_map, List.mem_range] at hp'
        obtain ⟨j, hj, rfl⟩ := hp'
        show slotVal y (vb + j) = R₀.posOf σ j
        rw [posOf_eq_pos, hc j hj, hp j hj]

theorem flowValL_cup (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.cup q) vb tb y
      t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.cup q) vb tb
      y t σ := by
  have hL : ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf).length =
      nTurns X ws letterCup (.cup q) := by
    rw [nTurns_cup]; simp [SymPlGH.Record.Direct.length_dualWord]
  have hc := h.2.2.2.2.2
  simp only [LiftedLetters.StrandCompatibleCL] at hc
  cases hrl : readsSel (readers := R₀.readerCount)
      ((portWordAt ws q ++ WordNode.dualWord (portWordAt ws q)).map X.letterOf)
      ((t.drop tb).take (nTurns X ws letterCup (.cup q))) with
  | none => simp only [hrl] at hc
  | some tw =>
      simp only [hrl] at hc
      have hF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.cup q) vb tb y t σ = tw := by
        unfold flowAt
        simp only [LiftedLetters.flowCL, hrl, Option.getD_some]
      have hp : ∀ i < nTurns X ws letterCup (.cup q), tw.pos i = slotVal t (tb + i) := fun i hi => by
        rw [pos_of_readsSel _ _ tw hrl i (hL ▸ hi), slotPos_eq_slotVal, slotVal_loc t tb _ hi]
      have hT := nTurns_cup X ws letterCup q
      have hlen : (outLettersC X ws (.cup (S := R₀.signature) q)).length = nTurns X ws letterCup (.cup q) := by
        rw [← hL]; rfl
      have ho : ∀ i < nTurns X ws letterCup (.cup q),
          (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.cup q) vb tb y).getD i FOrig.dflt =
            FOrig.plain (.turn (tb + i)) := by
        intro i hi
        rw [nTurns_cup] at hi
        simp [outFlowL, List.getD_eq_getElem?_getD, hi]
      refine ⟨by rw [hF, letters_of_readsSel _ _ tw hrl]; rfl, fun i hi _ => ?_, fun p hp' => ?_⟩
      · rw [hlen] at hi
        rw [ho i hi, hF, FOrig.val_plain, posOf_eq_pos, hp i hi]
        rfl
      · simp only [stepsFlowL, turnDiagPairs, List.mem_map, List.mem_range] at hp'
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hp'
        show slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))
        rw [← hp i (by omega), ← hp _ (by omega)]
        exact hc i hi

theorem flowValL_cap (ρ : H) (q : ℕ × Bool) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.cap q) vb tb y
      t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.cap q) vb tb
      y t σ := by
  by_cases h0 : turnCoords X letterCup ws (.cap q) = []
  · refine ⟨rfl, fun k hk => absurd hk (by simp [outLettersC]), fun p hp => ?_⟩
    simp only [stepsFlowL, h0, ↓reduceIte, List.not_mem_nil] at hp
  have hl : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length =
      (portWordAt ws q).length + (portWordAt ws q).length := by
    simp [SymPlGH.Record.Direct.length_dualWord]
  have hc := h.2.2.2.2.2
  simp only [LiftedLetters.StrandCompatibleCL, h0, ↓reduceIte] at hc
  cases hrl : readsSel (readers := R₀.readerCount)
      ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf)
      ((t.drop tb).take (nTurns X ws letterCup (.cap q))) with
  | none => simp only [hrl] at hc
  | some tw =>
      simp only [hrl] at hc
      obtain ⟨hag, hdiag⟩ := hc
      have hle := readsSel_length_le _ _ tw hrl
      have hp : ∀ i < (portWordAt ws q).length + (portWordAt ws q).length, tw.pos i = slotVal t (tb + i) := by
        intro i hi
        have hiτ : i < ((t.drop tb).take (nTurns X ws letterCup (.cap q))).length := by rw [hl] at hle; omega
        have hin : i < nTurns X ws letterCup (.cap q) := lt_of_lt_of_le hiτ (List.length_take_le _ _)
        rw [pos_of_readsSel _ _ tw hrl i (by rw [hl]; exact hi), slotPos_eq_slotVal, slotVal_loc t tb _ hin]
      refine ⟨rfl, fun k hk => absurd hk (by simp [outLettersC]), fun p hp' => ?_⟩
      simp only [stepsFlowL, h0, ↓reduceIte, turnDiagPairs, List.map_append, List.mem_append, List.mem_map,
        List.mem_range] at hp'
      rcases hp' with ⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      · show slotVal t (tb + i) = R₀.posOf σ i
        rw [posOf_eq_pos, hag i (by rw [hl]; exact hi), hp i hi]
      · show slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))
        rw [← hp i (by omega), ← hp _ (by omega)]
        exact hdiag i hi

theorem val_shiftTurn (l : ℕ) (s t₀ : ℕ × Bool) (tb : ℕ) (y t : List (Fin d)) (σ : SelWord R₀) {o : PosSrc}
    (ho : TabSrcOK X ws letterCup l s t₀ o) :
    PosSrc.val y t σ (PosSrc.shiftTurn tb o) =
      PosSrc.val [] ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))) σ o := by
  cases o with
  | inp j => rfl
  | turn i =>
      show slotVal t (tb + i) = slotVal ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))) i
      rw [slotVal_loc t tb _ ho]
  | var _ => exact ho.elim
  | occOut => rfl

theorem flowValL_table (ρ : H) (l : ℕ) (s t₀ : ℕ × Bool)
    (hT : TableValL X ws letterCup tabC tabF tabOrig tabSteps l s t₀) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.table l s t₀)
      vb tb y t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.table l s t₀)
      vb tb y t σ := by
  obtain ⟨⟨-, hsrc, hstep⟩, HV⟩ := hT
  have hτ : ((t.drop tb).take (nTurns X ws letterCup (.table l s t₀))).length =
      nTurns X ws letterCup (.table l s t₀) := by
    have := h.2.2.2.2.1; simp; omega
  obtain ⟨hl1, hC, hS⟩ := HV ρ _ σ h.1 hτ h.2.2.2.2.2
  have ho : ∀ k, (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.table l s t₀) vb tb y).getD k FOrig.dflt =
      FOrig.plain (PosSrc.shiftTurn tb ((tabOrig l s t₀).getD k .occOut)) := fun k =>
    FOrig.getD_map _ PosSrc.occOut rfl _ k
  have hok : ∀ k, TabSrcOK X ws letterCup l s t₀ ((tabOrig l s t₀).getD k .occOut) := by
    intro k
    simp only [List.getD_eq_getElem?_getD]
    cases hk : (tabOrig l s t₀)[k]? with
    | none => trivial
    | some o => exact hsrc o (List.mem_of_getElem? hk)
  refine ⟨hl1, fun k hk hne => ?_, fun p hp => ?_⟩
  · simp only [outLettersC, List.length_map] at hk
    rw [ho k] at hne ⊢
    rw [FOrig.val_plain, val_shiftTurn l s t₀ tb y t σ (hok k)]
    refine hC k hk fun e => hne ?_
    simp only [FOrig.plain, e]
    rfl
  · simp only [stepsFlowL, List.mem_map] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    simp only [FOrig.val_plain]
    rw [val_shiftTurn l s t₀ tb y t σ (hstep p₀ hp₀).1, val_shiftTurn l s t₀ tb y t σ (hstep p₀ hp₀).2]
    exact hS p₀ hp₀

end Values

theorem FOrig.fst_through_occOut (inner : List FOrig) (o : FOrig) (h : o.1 = .occOut) :
    (FOrig.through inner o).1 = .occOut := by
  obtain ⟨o, π⟩ := o
  simp only at h
  subst h
  rfl

theorem FOrig.fst_shiftInp_occOut (n : ℕ) (o : FOrig) (h : o.1 = .occOut) : (FOrig.shiftInp n o).1 = .occOut := by
  obtain ⟨o, π⟩ := o
  simp only at h
  subst h
  rfl

theorem FOrig.getD_append (l₁ l₂ : List FOrig) (k : ℕ) :
    (l₁ ++ l₂).getD k FOrig.dflt = if k < l₁.length then l₁.getD k FOrig.dflt else l₂.getD (k - l₁.length) FOrig.dflt := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with hk
  · rw [List.getElem?_append_left hk]
  · rw [List.getElem?_append_right (by omega)]

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)} {occVal : ℕ → Fin d}

/-- **A composite has its values along its strands** when its factors have theirs. -/
theorem flowValL_comp (ρ : H) (f g : CExpr R₀.signature)
    (hor : (occReadNode carries f g || occReadLeg carries f g) = false)
    (hfg : outLettersC X ws f = inLettersC X ws g) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (hlenf : (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y).length = (outLettersC X ws f).length)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.comp f g) vb
      tb y t σ)
    (IHf : ∀ σ : TSel R₀.readerCount,
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ f vb tb y t σ →
      FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ f vb tb y t σ)
    (IHg : ∀ σ : TSel R₀.readerCount,
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ →
      FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.comp f g) vb tb
      y t σ := by
  obtain ⟨hor1, hor2⟩ := Bool.or_eq_false_iff.mp hor
  have hnv := nVars_comp f g
  have hnt := nTurns_comp X ws letterCup f g
  have et : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.comp f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  have eF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.comp f g) vb tb y t σ =
      flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ) := by
    unfold flowAt
    simp only [LiftedLetters.flowCL]
    rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2]
  obtain ⟨hl, hlen, hr, ho, hTl, hc⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.comp f g) rfl vb y hlen hr ho
  simp only [LiftedLetters.StrandCompatibleCL, hor1, hor2, Bool.or_self, Bool.false_eq_true, ite_false] at hc
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2] at hc
  rw [hnt] at hTl
  obtain ⟨hFl, hOf, hSf⟩ := IHf σ ⟨hl, hlf, hrf, hof, by omega, hc.1⟩
  obtain ⟨hGl, hOg, hSg⟩ := IHg _ ⟨hFl.trans hfg, by omega, hrg, hog, by omega, hc.2⟩
  have tr : ∀ o : FOrig, (FOrig.through (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y) o).1 ≠
      .occOut → FOrig.val (R := R₀) y t σ (FOrig.through (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb
        y) o) = FOrig.val (R := R₀) y t
          (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ) o := by
    rintro ⟨o, π⟩ hne
    cases o with
    | inp j =>
        have hj : j < (outLettersC X ws f).length := by
          rw [← hlenf]
          by_contra hj
          apply hne
          show ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y).getD j FOrig.dflt).1 = .occOut
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
        have e := hOf j hj hne
        show π (((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y).getD j FOrig.dflt).2
          (((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y).getD j FOrig.dflt).1.val y t σ)) =
          π (R₀.posOf (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ) j)
        rw [e]
        rfl
    | turn i => rfl
    | var i => rfl
    | occOut => exact absurd rfl hne
  have hgetD : ∀ k, (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.comp f g) vb tb y).getD k FOrig.dflt =
      FOrig.through (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y)
        ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y).getD
          k FOrig.dflt) :=
    fun k => FOrig.getD_map _ FOrig.dflt rfl _ k
  refine ⟨by rw [eF]; exact hGl, fun k hk hne => ?_, fun p hp => ?_⟩
  · rw [hgetD] at hne ⊢
    rw [eF]
    have hne' : ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ g (vb + nVars f) (tb + nTurns X ws letterCup f)
        y).getD k FOrig.dflt).1 ≠ .occOut := fun e => hne (FOrig.fst_through_occOut _ _ e)
    rw [hOg k hk hne', tr _ hne]
  · simp only [stepsFlowL, hor1, Bool.false_eq_true, ite_false, List.mem_append, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hp
    rcases hp with hp | ⟨⟨q, hq, rfl⟩, hne⟩
    · exact hSf p hp
    · rw [tr _ hne.1, tr _ hne.2]
      exact hSg q hq

/-- **A tensor product has its values along its strands** when its factors have theirs, the first at the left lift
of the output of the second, on its part of the input moved by the top label of the second (`armMove`). -/
theorem flowValL_tensor (ρ : H) (f g : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (hlenf : (outFlowL T code act inProgram outP X ws letterCup tabOrig (permLift (outP g) ρ) f vb tb y).length =
      (outLettersC X ws f).length)
    (hbound : ∀ j, PosSrc.inp j ∈ outOrigins X ws letterCup tabOrig f vb tb → j < inLen ws f)
    (hbsteps : ∀ p ∈ strandSteps X ws letterCup carries tabOrig tabSteps f vb tb,
      (∀ j, p.1 = .inp j → j < inLen ws f) ∧ (∀ j, p.2 = .inp j → j < inLen ws f))
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ (.tensor f g) vb
      tb y t σ)
    (IHf : ∀ σ : TSel R₀.readerCount,
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal (permLift (outP g) ρ)
        f vb tb y t σ →
      FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps
        (permLift (outP g) ρ) f vb tb y t σ)
    (IHg : ∀ σ : TSel R₀.readerCount,
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ →
      FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ g (vb + nVars f)
        (tb + nTurns X ws letterCup f) y t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ (.tensor f g) vb tb
      y t σ := by
  have hnv := nVars_tensor f g
  have hnt := nTurns_tensor X ws letterCup f g
  have hn : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
  have et : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).take
      (nTurns X ws letterCup f) = (t.drop tb).take (nTurns X ws letterCup f) := by rw [hnt, take_loc]
  have et2 : ((t.drop tb).take (nTurns X ws letterCup (.tensor f g))).drop
      (nTurns X ws letterCup f) = (t.drop (tb + nTurns X ws letterCup f)).take (nTurns X ws letterCup g) := by
    rw [hnt, drop_loc]
  have eF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.tensor f g) vb tb y t σ =
      flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f vb tb y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ++
        flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ g (vb + nVars f)
          (tb + nTurns X ws letterCup f) y t (σ.drop (inLen ws f)) := by
    unfold flowAt
    simp only [LiftedLetters.flowCL]
    rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2]
  obtain ⟨hl, hlen, hr, ho, hTl, hc⟩ := h
  obtain ⟨⟨hlf, hrf, hof⟩, ⟨hlg, hrg, hog⟩⟩ :=
    flowHyps_split_vars (occVal := occVal) f g (.tensor f g) rfl vb y hlen hr ho
  simp only [LiftedLetters.StrandCompatibleCL] at hc
  rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, et, et2] at hc
  rw [hnt] at hTl
  have hlt : TSel.letters σ = inLettersC X ws f ++ inLettersC X ws g := hl
  have e1 : TSel.letters (σ.take (inLen ws f)) = inLettersC X ws f := by
    rw [TSel.letters_take, hlt, ← hn, List.take_left' rfl]
  obtain ⟨hFl, hOf, hSf⟩ := IHf _ ⟨by rw [T.letters_moveSel R₀.readerCount hreaders, e1], hlf, hrf, hof, by omega,
    hc.1⟩
  obtain ⟨hGl, hOg, hSg⟩ := IHg _ ⟨by rw [TSel.letters_drop, hlt, ← hn, List.drop_left' rfl], by omega, hrg, hog,
    by omega, hc.2⟩
  have tr_f : ∀ o : FOrig, (∀ j, o.1 = .inp j → j < inLen ws f) →
      FOrig.val (R := R₀) y t σ (FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb) o) =
        FOrig.val (R := R₀) y t (T.moveSel R₀.readerCount hreaders
          (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) o := by
    rintro ⟨o, π⟩ ho
    cases o with
    | inp j =>
        have hj := ho j rfl
        have hwl : j < (T.word (inLettersC X ws f) (permLift (inProgram f) (permLift (outP g) ρ))).length := by
          rw [T.length_word, hn]; exact hj
        have q1 := T.pos_moveSel R₀.readerCount hreaders
          (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
          (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)) e1
        show π (armMove T code act inProgram outP X ws f g ρ y vb j (R₀.posOf σ j)) = π (R₀.posOf _ j)
        conv_rhs => rw [posOf_eq_pos, q1, movePos_getElem _ _ _ j hwl, TSel.pos_take' σ hj]
        unfold armMove
        rw [List.getElem?_eq_getElem hwl]
        rfl
    | turn i => rfl
    | var i => rfl
    | occOut => rfl
  have tr_g : ∀ o : FOrig, FOrig.val (R := R₀) y t σ (FOrig.shiftInp (inLen ws f) o) =
      FOrig.val (R := R₀) y t (σ.drop (inLen ws f)) o := by
    rintro ⟨o, π⟩
    cases o with
    | inp j =>
        show π (R₀.posOf σ (j + inLen ws f)) = π (R₀.posOf (σ.drop (inLen ws f)) j)
        rw [SymPlGH.Evaluation.Odd.Record.posOf_drop', Nat.add_comm]
    | turn i => rfl
    | var i => rfl
    | occOut => rfl
  have hm : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f vb tb y t
      (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))).length = (outLettersC X ws f).length := by
    rw [← hFl]; simp [TSel.letters]
  have hO : ∀ k, (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.tensor f g) vb tb y).getD k FOrig.dflt =
      if k < (outLettersC X ws f).length then
        FOrig.move (armMove T code act inProgram outP X ws f g ρ y vb)
          ((outFlowL T code act inProgram outP X ws letterCup tabOrig (permLift (outP g) ρ) f vb tb y).getD k FOrig.dflt)
      else FOrig.shiftInp (inLen ws f)
        ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y).getD
          (k - (outLettersC X ws f).length) FOrig.dflt) := by
    intro k
    simp only [outFlowL]
    rw [FOrig.getD_append, List.length_map, hlenf, FOrig.getD_map _ FOrig.dflt rfl, FOrig.getD_map _ FOrig.dflt rfl]
  refine ⟨?_, fun k hk hne => ?_, fun p hp => ?_⟩
  · rw [eF, TSel.letters_append, hFl, hGl]; rfl
  · have hk' : k < (outLettersC X ws f).length + (outLettersC X ws g).length := by
      simpa [outLettersC] using hk
    rw [hO] at hne ⊢
    rw [eF, posOf_append_of _ _ hm]
    by_cases hk1 : k < (outLettersC X ws f).length
    · simp only [hk1, ite_true] at hne ⊢
      rw [FOrig.fst_move] at hne
      rw [hOf k hk1 hne, tr_f _ fun j e => hbound j (mem_of_getD_ne (by
        rw [← fst_getD_outFlowL (T := T) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
          (ρ := permLift (outP g) ρ) (y := y)]; exact e) (by simp))]
    · simp only [hk1, ite_false] at hne ⊢
      have hne' : ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ g (vb + nVars f)
          (tb + nTurns X ws letterCup f) y).getD (k - (outLettersC X ws f).length) FOrig.dflt).1 ≠ .occOut :=
        fun e => hne (FOrig.fst_shiftInp_occOut _ _ e)
      rw [hOg _ (by omega) hne', tr_g]
  · simp only [stepsFlowL, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hmem : (q.1.1, q.2.1) ∈ strandSteps X ws letterCup carries tabOrig tabSteps f vb tb := by
        rw [← fst_stepsFlowL T code act inProgram outP X ws letterCup carries tabOrig tabSteps (permLift (outP g) ρ) f vb tb y]
        exact List.mem_map_of_mem hq
      rw [tr_f _ (hbsteps _ hmem).1, tr_f _ (hbsteps _ hmem).2]
      exact hSf q hq
    · rw [tr_g, tr_g]
      exact hSg q hq

/-- **An occurrence read at its output** carries the slots of its output reader layer. -/
theorem flowValL_occRead (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (hnc : carries k = false)
    (htyp : R₀.signature.output k = ls) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ
      (.comp (.occ k) (.select ls)) vb tb y t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ
      (.comp (.occ k) (.select ls)) vb tb y t σ := by
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have hk : ∀ j (hj : j < ls.length),
      (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)) =
      CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++ CExpr.varKinds (CExpr.select (S := R₀.signature) ls)
        from rfl, ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have hl := h.2.1
  rw [nVars_comp, nocc, nsel] at hl
  obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls ((y.drop (vb + 1)).take ls.length)
    (by simp; omega) fun j hj => by
      rw [slotVal_loc y (vb + 1) _ hj]
      have := h.2.2.1 (1 + j) _ (hk j hj)
      rwa [← Nat.add_assoc] at this
  have hd : ((y.drop vb).take (nVars (CExpr.comp (S := R₀.signature) (.occ k) (.select ls)))).drop 1 =
      (y.drop (vb + 1)).take ls.length := by
    rw [nVars_comp, nocc, nsel, drop_loc]
  have hcl : ∀ g : RT.Perms, (couponOutL ρ k g σ).length = ls.length := by
    intro g
    have := congrArg List.length (couponLettersL ρ k g σ h.1)
    simp only [TSel.letters, List.length_map] at this
    rw [this, htyp]
  have hF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.comp (.occ k) (.select ls)) vb tb
      y t σ = tw := by
    unfold flowAt
    simp only [LiftedLetters.flowCL]
    rw [nocc, hd, htw]
    simp only [Option.map_some, Option.getD_some]
    rw [List.drop_eq_nil_of_le (le_of_eq (hcl _)), List.append_nil]
  have ho : ∀ j < ls.length, (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ (.comp (.occ k) (.select ls)) vb
      tb y).getD j FOrig.dflt = FOrig.plain (.var (vb + 1 + j)) := by
    intro j hj
    simp [outFlowL, List.getD_eq_getElem?_getD, hj, FOrig.through, FOrig.plain, nocc]
  refine ⟨by rw [hF, letters_of_readsSel _ _ tw htw]; rfl, fun j hj _ => ?_, fun p hp => ?_⟩
  · have hj' : j < ls.length := hj
    rw [ho j hj', hF, FOrig.val_plain, posOf_eq_pos, pos_of_readsSel _ _ tw htw j hj', slotPos_eq_slotVal,
      slotVal_loc y (vb + 1) _ hj']
    rfl
  · simp [stepsFlowL, occReadNode, hnc] at hp

/-- **A decoder read at its output beside the identity of its leg** carries the slots of its reader layer at the
outputs but the leg, which keeps an output of an occurrence; its strands have no link. -/
theorem flowValL_occReadLeg (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (ρ : H) (k : Fin R₀.signature.coupons) (ls : List (Fin R₀.letters)) (w : ℕ × Bool)
    (htyp : R₀.signature.output k = ls ++ (portWordAt ws w).map X.letterOf) (vb tb : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount)
    (h : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ) :
    FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ := by
  have nsel : nVars (CExpr.select (S := R₀.signature) ls) = ls.length := by simp [nVars, CExpr.varKinds]
  have nocc : nVars (CExpr.occ (S := R₀.signature) k) = 1 := rfl
  have nleg : nVars (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) = ls.length := by
    rw [nVars_tensor, nsel]; rfl
  have nall : nVars (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      1 + ls.length := by rw [nVars_comp, nocc, nleg]
  have hk : ∀ j (hj : j < ls.length), (CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k)
      (.tensor (.select ls) (.identity w))))[1 + j]? = some (some ls[j]) := by
    intro j hj
    rw [show CExpr.varKinds (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))) =
      CExpr.varKinds (CExpr.occ (S := R₀.signature) k) ++
        CExpr.varKinds (CExpr.tensor (S := R₀.signature) (.select ls) (.identity w)) from rfl,
      ← nocc, varKinds_append_right]
    simp [CExpr.varKinds, hj]
  have hl := h.2.1
  rw [nall] at hl
  obtain ⟨tw, htw⟩ := readsSel_isSome (readers := R₀.readerCount) ls ((y.drop (vb + 1)).take ls.length)
    (by simp; omega) fun j hj => by
      rw [slotVal_loc y (vb + 1) _ hj]
      have := h.2.2.1 (1 + j) _ (hk j hj)
      rwa [← Nat.add_assoc] at this
  have hd : ((y.drop vb).take (nVars (CExpr.comp (S := R₀.signature) (.occ k)
      (.tensor (.select ls) (.identity w))))).drop 1 = (y.drop (vb + 1)).take ls.length := by
    rw [nall, drop_loc]
  set O := couponOutL ρ k (topCL code act inProgram outP (.occ k) (((y.drop vb).take
    (nVars (CExpr.comp (S := R₀.signature) (.occ k) (.tensor (.select ls) (.identity w))))).take 1) ρ) σ with hO
  have hlet : O.letters = ls ++ (portWordAt ws w).map X.letterOf := by
    rw [hO, couponLettersL ρ k _ σ h.1, htyp]
  have hF : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y t σ = tw ++ O.drop ls.length := by
    unfold flowAt
    simp only [LiftedLetters.flowCL]
    rw [nocc, hd, ← hO]
    simp only [nsel, inLen, List.take_take, min_self, LiftedLetters.topCL_identity, T.moveSel_one, List.drop_take, Nat.sub_self,
      List.take_zero, htw, Option.map_some, Option.getD_some, List.append_nil]
  have htl : tw.letters = ls := letters_of_readsSel _ _ tw htw
  have htwl : tw.length = ls.length := by
    have := congrArg List.length htl
    simpa [TSel.letters] using this
  have ho : ∀ j < ls.length, (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y).getD j FOrig.dflt =
        FOrig.plain (.var (vb + 1 + j)) := by
    intro j hj
    simp only [outFlowL]
    rw [FOrig.getD_map _ FOrig.dflt rfl, FOrig.getD_append]
    simp [hj, List.getD_eq_getElem?_getD, FOrig.move, FOrig.through, FOrig.plain, nocc]
  have ho' : ∀ j, ls.length ≤ j → ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ
      (.comp (.occ k) (.tensor (.select ls) (.identity w))) vb tb y).getD j FOrig.dflt).1 = .occOut := by
    intro j hj
    rw [fst_getD_outFlowL]
    simp only [outOrigins, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_append_right (by simpa using hj)]
    simp only [List.length_map, List.length_range, List.getElem?_map]
    by_cases hr : j - ls.length < (portWordAt ws w).length
    · rw [List.getElem?_range hr]
      simp only [Option.map_some, Option.getD_some, PosSrc.through, PosSrc.shiftInp, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split_ifs <;> rfl
    · rw [List.getElem?_eq_none (by simpa using hr)]
      rfl
  refine ⟨?_, fun j hj hne => ?_, fun p hp => ?_⟩
  · rw [hF, TSel.letters_append, htl, TSel.letters_drop, hlet, List.drop_left' (by simp)]
    rfl
  · by_cases hj' : j < ls.length
    · rw [ho j hj', hF, FOrig.val_plain, posOf_eq_pos, TSel.pos_append_left' tw _ (by omega),
        pos_of_readsSel _ _ tw htw j hj', slotPos_eq_slotVal, slotVal_loc y (vb + 1) _ hj']
      rfl
    · exact absurd (ho' j (by omega)) hne
  · simp [stepsFlowL, occReadNode, FOrig.through, FOrig.move, FOrig.plain, FOrig.shiftInp, outFlowL,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, FOrig.dflt] at hp
    obtain ⟨⟨a, -, rfl⟩, -, h2⟩ := hp
    split_ifs at h2 <;> simp at h2

/-- **The values along the strands at a reading compatible at a right lift** (Lemma 14.46 in
the labelled frame): at a reading at the lift with reader values in range and a compatible turn tuple, every position
at the output whose origin is not the output of an occurrence is the value of its framed origin, and the two framed
values of every link are equal. -/
theorem flowValL_of_hyps (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount), LetTyped X ws c →
      TablesValL X ws letterCup tabC tabF tabOrig tabSteps c →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ →
      FlowValL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps ρ c vb tb y t σ
  | .occ k, ρ, vb, tb, σ, _, _, h => flowValL_occ couponLettersL ρ k vb tb y t σ h
  | .read a, ρ, vb, tb, σ, _, _, h => flowValL_read ρ a vb tb y t σ h
  | .select ls, ρ, vb, tb, σ, _, _, h => flowValL_select ρ ls vb tb y t σ h
  | .identity q, ρ, vb, tb, σ, _, _, h => flowValL_identity ρ q vb tb y t σ h
  | .cup q, ρ, vb, tb, σ, _, _, h => flowValL_cup ρ q vb tb y t σ h
  | .cap q, ρ, vb, tb, σ, _, _, h => flowValL_cap ρ q vb tb y t σ h
  | .table l s t₀, ρ, vb, tb, σ, _, hT, h => flowValL_table ρ l s t₀ hT vb tb y t σ h
  | .comp f g, ρ, vb, tb, σ, htyp, hT, h => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      by_cases hor : occReadNode carries f g = true
      · obtain ⟨k, ls, rfl, rfl, hnc⟩ := eq_of_occReadNode hor
        exact flowValL_occRead couponLettersL ρ k ls hnc hfg vb tb y t σ h
      · have hor' : occReadNode carries f g = false := by simpa using hor
        by_cases hleg : occReadLeg carries f g = true
        · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hleg
          exact flowValL_occReadLeg couponLettersL ρ k ls w hfg vb tb y t σ h
        · have hleg' : occReadLeg carries f g = false := by simpa using hleg
          exact flowValL_comp ρ f g (by rw [hor', hleg']; rfl) hfg vb tb y t σ
            (length_outFlowL ρ f vb tb y (tablesShape_of_tablesValL X ws letterCup tabC tabF tabOrig tabSteps f hT.1))
            h (fun σ => flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hT.1)
            (fun σ => flowValL_of_hyps couponLettersL y t g ρ _ _ σ htg hT.2)
  | .tensor f g, ρ, vb, tb, σ, htyp, hT, h =>
      flowValL_tensor ρ f g vb tb y t σ
        (length_outFlowL _ f vb tb y (tablesShape_of_tablesValL X ws letterCup tabC tabF tabOrig tabSteps f hT.1))
        (inp_lt_shape X ws letterCup carries tabOrig tabSteps f vb tb
          (tablesShape_of_tablesValL X ws letterCup tabC tabF tabOrig tabSteps f hT.1)).1
        (inp_lt_shape X ws letterCup carries tabOrig tabSteps f vb tb
          (tablesShape_of_tablesValL X ws letterCup tabC tabF tabOrig tabSteps f hT.1)).2
        h (fun σ => flowValL_of_hyps couponLettersL y t f (permLift (outP g) ρ) vb tb σ htyp.1 hT.1)
        (fun σ => flowValL_of_hyps couponLettersL y t g ρ _ _ σ htyp.2 hT.2)

end Nodes

end SymPlGH.Paper.Section14Record
