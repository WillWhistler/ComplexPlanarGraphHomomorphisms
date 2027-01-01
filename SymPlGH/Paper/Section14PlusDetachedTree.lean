module

public import SymPlGH.Paper.Section14PlusDetachedNatural

/-!
# The disc of a detached tree against its tree map, subtree by subtree (proof of Lemma 14.36, with Lemma 14.43)

The expansion writes a subtree of a detached tree as its tree map `φ : A → Y` from the colour of its branch to its string
(`PlusCatalogue.treeMap`); the disc of the subtree (`detTree`) has the port `A^∨ A A`, the dual colour, the branch and
the loop, and the string of the subtree as its front. The **bent tree map** (`bentE`)
`(1_{A^∨} ⊗ φ ⊗ 1_A) ; (1_{A^∨} ⊗ χ_Y) ; (ε ⊗ 1_Y)`, the map followed by the loop passing its string from its right and
the cap of the dual colour with the loop, is a map `A^∨ A A → Y` with the same local tensors as the disc, in the same
order.

* `DenSim`: two compressed expressions with keys have the same words and the same summed terms at the unit at every
  lift and every valuation, each reading the valuation in absolute names at its own coordinates.
* `DetHyps`: the facts of the data used at a detached tree: the colours have permutation one, the twists are unitary
  and multiplicative at one, the equality tensor of two legs is natural at every lift, the move of the codes to a lift
  fixes the code of `1` and is injective, and the crossings, cups and caps of the expansion are natural at every lift.
* `TreeSim`, `ForestSim`: the disc of a subtree (of the further subtrees of an equality tensor) simulates its bent
  tree map.
* The cases of the induction over the tree: `ReadoutCase`, `CrossingCase`, `EqualityCase`, `ForestConsCase`; the
  forest of one subtree and the corner are settled here (`forestSim_single`, `treeSim_corner`), and
  `treeSim_of_cases` is the induction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped Kronecker

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **Two compressed expressions with keys have the same words and the same summed terms at the unit**, at every lift
and every valuation, each reading the valuation in absolute names at the coordinates of its own variables. -/
def DenSim (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram) (cT : CExpr S) (kT : List PlusVarKey)
    (cD : CExpr S) (kD : List PlusVarKey) : Prop :=
  ∀ (uT vT uD vD : List (Fin n)) (eT : Expr S uT vT) (eD : Expr S uD vD) (psT psD : List ℕ),
    CExpr.expandVars X ws cT = some (⟨uT, vT, eT⟩, psT) → CExpr.expandVars X ws cD = some (⟨uD, vD, eD⟩, psD) →
      uT = uD ∧ vT = vD ∧
        ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)),
          HEq (Dt.den ρ eT (Dt.keyCodesL ρ eT α kT psT)) (Dt.den ρ eD (Dt.keyCodesL ρ eD α kD psD))

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The bent tree map**: the map `φ` of a subtree between the dual colour and the loop, then the loop passing the
string `Y` of the subtree from its right, then the cap of the dual colour with the loop. -/
def bentE (s : Bool) (Y : List (ℕ × Bool)) (φ : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s true)) (.tensor φ (.identity (Cat.colourPort ws s false))))
    (.comp (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossLeft ws s false Y))
      (.tensor (.cap (Cat.colourPort ws s false)) (Cat.idPorts ws Y)))

/-- **The facts of the data used at a detached tree of the side `s`.** -/
structure DetHyps (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool) : Prop where
  /-- The colour and its dual have permutation one. -/
  sigma_colour : letI := Dt.grp; ∀ c, Dt.σ (X.letterOf (Cat.colourLetter s c)) = 1
  /-- The twists are unitary. -/
  B_unitary : ∀ t, Dt.B t * Dt.R.adj (Dt.B t) = 1
  /-- The twist of the lift one is one. -/
  B_one : letI := Dt.grp; Dt.B 1 = 1
  /-- The equality tensor of two legs is natural at every lift. -/
  two_natural : letI := Dt.grp; ∀ k, Cat.eqTwo s = some k → ∀ ρ, Dt.R.LiftNatural Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B ρ k
  /-- The move of the codes to a lift fixes the code of `1`. -/
  move_one : ∀ l, Dt.occMove l (Dt.code 1) = Dt.code 1
  /-- The move of the codes to a lift is injective. -/
  move_inj : ∀ l, Function.Injective (Dt.occMove l)
  /-- The crossings of the expansion are natural at every lift. -/
  cross_natural : ∀ (ws' : WordProgram) (c : Bool) (p : ℕ × Bool) {u v : List (Fin P.R.letters)}
    (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws' (Cat.crossProgram ws s c p) = some (⟨u, v, e⟩, ps) →
      ∀ ρ, Dt.R.TwistedBy Dt.laws 1 (Dt.den ρ e (fun _ => none))
  /-- The cups of the expansion are natural at every lift. -/
  cup_natural : ∀ (ws' : WordProgram) (p : ℕ × Bool) {u v : List (Fin P.R.letters)}
    (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws' (.cup p) = some (⟨u, v, e⟩, ps) → ∀ ρ, Dt.R.TwistedBy Dt.laws 1 (Dt.den ρ e (fun _ => none))
  /-- The caps of the expansion are natural at every lift. -/
  cap_natural : ∀ (ws' : WordProgram) (p : ℕ × Bool) {u v : List (Fin P.R.letters)}
    (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws' (.cap p) = some (⟨u, v, e⟩, ps) → ∀ ρ, Dt.R.TwistedBy Dt.laws 1 (Dt.den ρ e (fun _ => none))
  /-- The crossings of the colour with a string act trivially on the register at every lift: their summed term at the
  unit is the identity of `R` beside their value. -/
  crossLeft_regTrivial : ∀ (ws' : WordProgram) (c : Bool) (Y : List (ℕ × Bool)) {u v : List (Fin P.R.letters)}
    (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws' (Cat.crossLeft ws s c Y) = some (⟨u, v, e⟩, ps) →
      ∀ ρ, Dt.den ρ e (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat e
  /-- The same for the crossings of the colour from the left of a string. -/
  crossRight_regTrivial : ∀ (ws' : WordProgram) (c : Bool) (Y : List (ℕ × Bool)) {u v : List (Fin P.R.letters)}
    (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws' (Cat.crossRight ws s c Y) = some (⟨u, v, e⟩, ps) →
      ∀ ρ, Dt.den ρ e (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat e
  /-- The cups act trivially on the register at every lift. -/
  cup_regTrivial : ∀ (ws' : WordProgram) (p : ℕ × Bool) {u v : List (Fin P.R.letters)}
    (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws' (.cup p) = some (⟨u, v, e⟩, ps) →
      ∀ ρ, Dt.den ρ e (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat e
  /-- The caps act trivially on the register at every lift. -/
  cap_regTrivial : ∀ (ws' : WordProgram) (p : ℕ × Bool) {u v : List (Fin P.R.letters)}
    (e : Expr P.R.signature u v) (ps : List ℕ),
    CExpr.expandVars X ws' (.cap p) = some (⟨u, v, e⟩, ps) →
      ∀ ρ, Dt.den ρ e (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat e

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature) (i : ℕ) (s : Bool)

/-- **The disc of a subtree simulates its bent tree map**, at the counter `j` and every list of gaps. -/
def TreeSim (t : RTree) (j : ℕ) : Prop :=
  ∀ (G : List ℕ) (Δ : Disc Letter (Section14Composite.Piece P)) (j' : ℕ) (φ : CExpr P.R.signature) (j'' : ℕ) (l : List Item),
    detTree Cat ws leg i s t j G = some (Δ, j') → Cat.treeMap ws leg i s t j = some (φ, j'') → t.items = some l →
      t.NodesBelow ws.length → RTree.SpellsV Cat ws s t →
      DenSim Dt X (Cat.plusProgram ws) (bentE Cat ws s (Cat.ports ws (dualItems l)) φ) (treeKeys Cat leg i s t j).1
        (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) (treeKeys Cat leg i s t j).1

/-- **The disc of the further subtrees of an equality tensor simulates their bent map.** -/
def ForestSim (cs : RForest) (j : ℕ) : Prop :=
  ∀ (G : List ℕ) (Δ : Disc Letter (Section14Composite.Piece P)) (j' : ℕ) (φ : CExpr P.R.signature) (j'' : ℕ) (l : List Item),
    detForest Cat ws leg i s cs j G = some (Δ, j') → Cat.forestMap ws leg i s cs j = some (φ, j'') →
      cs.items = some l → cs.NodesBelow ws.length → RForest.SpellsV Cat ws s cs →
      DenSim Dt X (Cat.plusProgram ws) (bentE Cat ws s (Cat.ports ws (dualItems l)) φ) (forestKeys Cat leg i s cs j).1
        (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) (forestKeys Cat leg i s cs j).1

/-- **The case of a listed readout** with its absorbed crossings. -/
def ReadoutCase : Prop := ∀ (x k p dd j : ℕ), TreeSim Cat ws leg Dt X i s (.readout x k p dd) j

/-- **The case of a crossing**, from the subtree below at the same counter. -/
def CrossingCase : Prop :=
  ∀ (x p : ℕ) (inv : Bool) (c : RTree) (j : ℕ), TreeSim Cat ws leg Dt X i s c j →
    TreeSim Cat ws leg Dt X i s (.crossing x p inv c) j

/-- **The case of an equality tensor**, from its further subtrees at the same counter. -/
def EqualityCase : Prop :=
  ∀ (cs : RForest) (j : ℕ), ForestSim Cat ws leg Dt X i s cs j → TreeSim Cat ws leg Dt X i s (.equality cs) j

/-- **The case of several further subtrees**: the equality tensor of three legs, the further subtrees and the first, from
the first subtree and the rest at every counter. -/
def ForestConsCase : Prop :=
  ∀ (t : RTree) (t' : RTree) (rest : RForest) (j : ℕ), (∀ j', TreeSim Cat ws leg Dt X i s t j') →
    (∀ j', ForestSim Cat ws leg Dt X i s (.cons t' rest) j') →
      ForestSim Cat ws leg Dt X i s (.cons t (.cons t' rest)) j

/-- **A corner has no disc.** -/
theorem treeSim_corner (c j : ℕ) : TreeSim Cat ws leg Dt X i s (.corner c) j := by
  intro G Δ j' φ j'' l hD
  simp [detTree] at hD

/-- **An empty forest has no disc.** -/
theorem forestSim_nil (j : ℕ) : ForestSim Cat ws leg Dt X i s .nil j := by
  intro G Δ j' φ j'' l hD
  simp [detForest] at hD

/-- **A forest of one subtree is that subtree.** -/
theorem forestSim_single (t : RTree) (j : ℕ) (h : TreeSim Cat ws leg Dt X i s t j) :
    ForestSim Cat ws leg Dt X i s (.cons t .nil) j := by
  intro G Δ j' φ j'' l hD hφ hl hb hsp
  have hD' : detTree Cat ws leg i s t j G = some (Δ, j') := by simpa [detForest] using hD
  have hφ' : Cat.treeMap ws leg i s t j = some (φ, j'') := by simpa [PlusCatalogue.forestMap] using hφ
  have hl' : t.items = some l := by
    simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨l₁, h₁, l₂, h₂, rfl⟩ := hl
    simp only [Option.some.injEq] at h₂
    subst h₂
    simpa using h₁
  have hk : (forestKeys Cat leg i s (.cons t .nil) j).1 = (treeKeys Cat leg i s t j).1 := by
    simp [forestKeys]
  rw [hk]
  exact h G Δ j' φ j'' l hD' hφ' hl' hb.1 hsp.1

mutual
/-- **The induction over the tree**: from the cases, the disc of every subtree simulates its bent tree map. -/
theorem treeSim_of_cases (hR : ReadoutCase Cat ws leg Dt X i s) (hC : CrossingCase Cat ws leg Dt X i s)
    (hE : EqualityCase Cat ws leg Dt X i s) (hF : ForestConsCase Cat ws leg Dt X i s) :
    ∀ (t : RTree) (j : ℕ), TreeSim Cat ws leg Dt X i s t j
  | .equality cs, j => hE cs j (forestSim_of_cases hR hC hE hF cs j)
  | .crossing x p inv c, j => hC x p inv c j (treeSim_of_cases hR hC hE hF c j)
  | .readout x k p dd, j => hR x k p dd j
  | .corner c, j => treeSim_corner Cat ws leg Dt X i s c j

/-- The same for the further subtrees of an equality tensor. -/
theorem forestSim_of_cases (hR : ReadoutCase Cat ws leg Dt X i s) (hC : CrossingCase Cat ws leg Dt X i s)
    (hE : EqualityCase Cat ws leg Dt X i s) (hF : ForestConsCase Cat ws leg Dt X i s) :
    ∀ (cs : RForest) (j : ℕ), ForestSim Cat ws leg Dt X i s cs j
  | .nil, j => forestSim_nil Cat ws leg Dt X i s j
  | .cons t .nil, j => forestSim_single Cat ws leg Dt X i s t j (treeSim_of_cases hR hC hE hF t j)
  | .cons t (.cons t' rest), j => hF t t' rest j (fun j' => treeSim_of_cases hR hC hE hF t j')
      (fun j' => forestSim_of_cases hR hC hE hF (.cons t' rest) j')
end

/-! ## The core of the case of a crossing -/

/-- **The map of a crossing** by the string of the node `p` round the map `φ` of the subtree below (as
`PlusCatalogue.treeMap`): the cup of the string, the colour passing the first leg, the map beside the legs. -/
def crossT (s : Bool) (p : ℕ) (inv : Bool) (φ : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.colourPort ws s false))
      (.cup (if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true))))
    (.comp (.tensor (Cat.crossRight ws s false [if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true)])
        (.identity (if inv then (Cat.flatAddr ws p, true) else (Cat.flatAddr ws p, false))))
      (.tensor (.identity (if inv then (Cat.flatAddr ws p, false) else (Cat.flatAddr ws p, true)))
        (.tensor φ (.identity (if inv then (Cat.flatAddr ws p, true) else (Cat.flatAddr ws p, false))))))

/-- The items of a crossing round the items of the subtree below. -/
def crossItems (p : ℕ) (inv : Bool) (l : List Item) : List Item :=
  if inv then Item.node p false :: l ++ [Item.node p true] else Item.node p true :: l ++ [Item.node p false]

/-- **The core of the case of a crossing**: where the disc `Δ` of a subtree simulates its bent map, the wraps of `Δ` by
the blocks of the string of the node `p`, cut at any positions, simulate the bent map of the crossing. -/
def CrossCore : Prop :=
  ∀ (p : ℕ) (inv : Bool) (cuts : List ℕ) (l : List Item) (φ : CExpr P.R.signature)
    (Δ : Disc Letter (Section14Composite.Piece P)) (K : List PlusVarKey), p < ws.length →
    (∀ q ∈ Cat.ports ws (dualItems l), Cat.PortOK ws q) →
    DenSim Dt X (Cat.plusProgram ws) (bentE Cat ws s (Cat.ports ws (dualItems l)) φ) K
      (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) K →
    DenSim Dt X (Cat.plusProgram ws) (bentE Cat ws s (Cat.ports ws (dualItems (crossItems p inv l))) (crossT Cat ws s p inv φ))
      K (flatten Cat ws (Disc.term (plusKinds Cat ws) (crossWraps Cat ws s (refsCut Cat ws (p + 1) p (!inv) cuts) Δ))) K

/-- **The case of a crossing from its core.** -/
theorem crossingCase_of_core (h : CrossCore Cat ws Dt X s)
    (hport : ∀ (c : RTree) (lc : List Item), c.items = some lc → c.NodesBelow ws.length →
      ∀ q ∈ Cat.ports ws (dualItems lc), Cat.PortOK ws q) : CrossingCase Cat ws leg Dt X i s := by
  intro x p inv c j hc G Δ j' φ j'' l hD hφ hl hb hsp
  simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
  obtain ⟨⟨Δc, jc⟩, hDc, rfl, -⟩ := hD
  simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff, Prod.mk.injEq] at hφ
  obtain ⟨⟨φc, jc'⟩, hφc, rfl, -⟩ := hφ
  simp only [RTree.items, Option.map_eq_some_iff] at hl
  obtain ⟨lc, hlc, rfl⟩ := hl
  have hk : (treeKeys Cat leg i s (.crossing x p inv c) j).1 = (treeKeys Cat leg i s c j).1 := by
    simp [treeKeys]
  rw [hk]
  have hcross : (if inv then Item.node p false :: lc ++ [Item.node p true]
      else Item.node p true :: lc ++ [Item.node p false]) = crossItems p inv lc := rfl
  rw [hcross]
  exact h p inv _ lc φc Δc _ hb.1 (hport c lc hlc hb.2) (hc _ Δc jc φc jc' lc hDc hφc hlc hb.2 hsp)

end SymPlGH.Paper.Section14Record
