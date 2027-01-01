module

public import SymPlGH.Paper.Section14CompositePorts

/-!
# The pairings of the family of discs (Section 14.10, Lemma 14.43)

Every pairing of the family of the disc of a node of the expressions pairs its string `Y Y^∨` by a closing, the cap
of a port, or by a rotation, the cap of the leaves of the string `Y^∨` (`Record.familyPairs`). The pairings are those
of the closings and of the rotations of the nodes and of the discs of the maps of rotated forms; a cup placed in a
front, the wraps of a rotation, the discs of a detached tree and the constructions (C1) keep the pairings of the
family and add none (`Disc.pairsIn_insertCup`, `pairsIn_wrapItems`, `pairsIn_detached`).

* `Disc.PairOK`, `Disc.PairsIn`, `Body.PairsIn`: a property of the string and of the part of every pairing of the
  family;
* `Disc.pairsIn_insertCup`, `Disc.pairsIn_insertCups`: a cup placed in a front keeps it;
* `PlusPairPiece`: the part of a pairing is the cap of a port or the cap of the leaves of `Y^∨`;
* `Record.familyPairs`: **every pairing of the family of the disc of a node has such a part**.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Generic

variable {W A : Type} (K : Kinds W A) (G : List W → A → Prop)

/-- The property `G` of the string `Y` and of the part of a pairing; every other disc has it. -/
def Disc.PairOK : Disc W A → Prop
  | .pairing _ _ Y _ pp => G Y pp
  | _ => True

/-- Every pairing of the family of a disc has the property `G`. -/
def Disc.PairsIn (Δ : Disc W A) : Prop := ∀ e ∈ Δ.family, Disc.PairOK G e.1

/-- Every pairing of the families of the discs of a construction (C1) has the property `G`. -/
def Body.PairsIn (b : Body W A) : Prop := ∀ e ∈ b.family, Disc.PairOK G e.1

variable {G}

theorem pairsIn_map {l : List (Disc W A × List Step)} {f : List Step → List Step}
    (h : ∀ e ∈ l, Disc.PairOK G e.1) : ∀ e ∈ l.map (fun e => (e.1, f e.2)), Disc.PairOK G e.1 := by
  intro e he
  simp only [List.mem_map] at he
  obtain ⟨e', h', rfl⟩ := he
  exact h e' h'

theorem pairsIn_of_map {l : List (Disc W A × List Step)} {f : List Step → List Step}
    (h : ∀ e ∈ l.map (fun e => (e.1, f e.2)), Disc.PairOK G e.1) : ∀ e ∈ l, Disc.PairOK G e.1 :=
  fun e he => h (e.1, f e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem Body.pairsIn_nil : Body.PairsIn G (.nil : Body W A) := fun e he => by simp [Body.family] at he

theorem Body.pairsIn_disc {d : Disc W A} {r : Body W A} :
    Body.PairsIn G (.disc d r) ↔ Disc.PairsIn G d ∧ Body.PairsIn G r := by
  unfold Body.PairsIn Disc.PairsIn
  simp only [Body.family, List.mem_append]
  exact ⟨fun h => ⟨pairsIn_of_map fun e he => h e (Or.inl he), pairsIn_of_map fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (pairsIn_map h.1 e) (pairsIn_map h.2 e)⟩

theorem Body.pairsIn_leg {w : List W} {r : Body W A} : Body.PairsIn G (.leg w r) ↔ Body.PairsIn G r := by
  unfold Body.PairsIn
  simp only [Body.family]
  exact ⟨pairsIn_of_map, pairsIn_map⟩

theorem Disc.pairsIn_local {p : List W} {lam : Option (Term W A)} {b : Body W A} :
    Disc.PairsIn G (.local p lam b) ↔ Body.PairsIn G b := by
  unfold Disc.PairsIn Body.PairsIn
  cases lam with
  | none =>
      simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.PairOK, true_and]
  | some l =>
      simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.PairOK, true_and]
      exact ⟨pairsIn_of_map, pairsIn_map⟩

theorem Disc.pairsIn_wrap {p X : List W} {chi : Term W A} {d : Disc W A} :
    Disc.PairsIn G (.wrap p X chi d) ↔ Disc.PairsIn G d := by
  unfold Disc.PairsIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.PairOK, true_and]
  exact ⟨pairsIn_of_map, pairsIn_map⟩

theorem Disc.pairsIn_bend {X : List W} : Disc.PairsIn G (.bend X : Disc W A) := by
  unfold Disc.PairsIn
  simp [Disc.family, Disc.PairOK]

theorem Disc.pairsIn_pairing {d : Disc W A} {L Y R : List W} {pp : A} :
    Disc.PairsIn G (.pairing d L Y R pp) ↔ G Y pp ∧ Disc.PairsIn G d := by
  unfold Disc.PairsIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.PairOK]
  exact and_congr_right fun _ => ⟨pairsIn_of_map, pairsIn_map⟩

theorem Disc.pairsIn_bendFront {q X : List W} {d : Disc W A} :
    Disc.PairsIn G (.bendFront q d X) ↔ Disc.PairsIn G d := by
  unfold Disc.PairsIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.PairOK, true_and]
  exact ⟨pairsIn_of_map (f := fun p => Step.compR :: Step.tens_l :: p),
    pairsIn_map (f := fun p => Step.compR :: Step.tens_l :: p)⟩

/-- A pairing of the family of a disc with the property `G` has it at its string and its part. -/
theorem Disc.PairsIn.pairing {Δ : Disc W A} (h : Disc.PairsIn G Δ) {e : Disc W A × List Step} (he : e ∈ Δ.family)
    {d : Disc W A} {L Y R : List W} {pp : A} (hx : e.1 = .pairing d L Y R pp) : G Y pp := by
  have := h e he
  rw [hx] at this
  exact this

theorem Disc.pairsIn_junction {p : List W} {d d' : Disc W A} (h : Disc.PairsIn G d) (h' : Disc.PairsIn G d') :
    Disc.PairsIn G (.local p none (.disc d (.disc d' .nil))) :=
  Disc.pairsIn_local.mpr (Body.pairsIn_disc.mpr ⟨h, Body.pairsIn_disc.mpr ⟨h', Body.pairsIn_nil⟩⟩)

variable (G)

mutual
/-- **A cup placed in a front** keeps the pairings of the family: the discs that it adds are no pairings, and a
pairing it passes keeps its string and its part. -/
theorem Disc.pairsIn_insertCup : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Disc.PairsIn G Δ →
    Disc.PairsIn G (Δ.insertCup K n X)
  | .local p lam b, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.pairsIn_junction Disc.pairsIn_bend h
      · exact Disc.pairsIn_junction h Disc.pairsIn_bend
      · exact Disc.pairsIn_local.mpr (Body.pairsIn_insertCup b n X (Disc.pairsIn_local.mp h))
  | .wrap p Y chi d, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.pairsIn_junction Disc.pairsIn_bend h
      · exact Disc.pairsIn_junction h Disc.pairsIn_bend
      · exact Disc.pairsIn_wrap.mpr (Disc.pairsIn_insertCup d _ X (Disc.pairsIn_wrap.mp h))
  | .bend Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.pairsIn_junction Disc.pairsIn_bend h
      · exact Disc.pairsIn_junction h Disc.pairsIn_bend
      · exact Disc.pairsIn_wrap.mpr Disc.pairsIn_bend
  | .pairing d L Y R pp, n, X, h => by
      have hd := Disc.pairsIn_pairing.mp h
      unfold Disc.insertCup
      split_ifs
      · exact Disc.pairsIn_junction Disc.pairsIn_bend h
      · exact Disc.pairsIn_junction h Disc.pairsIn_bend
      · exact Disc.pairsIn_pairing.mpr ⟨hd.1, Disc.pairsIn_insertCup d n X hd.2⟩
      · exact Disc.pairsIn_pairing.mpr ⟨hd.1, Disc.pairsIn_insertCup d _ X hd.2⟩
  | .bendFront q d Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.pairsIn_junction Disc.pairsIn_bend h
      · exact Disc.pairsIn_junction h Disc.pairsIn_bend
      · exact Disc.pairsIn_bendFront.mpr (Disc.pairsIn_insertCup d n X (Disc.pairsIn_bendFront.mp h))

theorem Body.pairsIn_insertCup : ∀ (b : Body W A) (n : ℕ) (X : List W), Body.PairsIn G b →
    Body.PairsIn G (b.insertCup K n X)
  | .nil, _, X, _ => by
      unfold Body.insertCup
      exact Body.pairsIn_disc.mpr ⟨Disc.pairsIn_bend, Body.pairsIn_nil⟩
  | .disc d r, n, X, h => by
      have h' := Body.pairsIn_disc.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.pairsIn_disc.mpr ⟨Disc.pairsIn_insertCup d n X h'.1, h'.2⟩
      · exact Body.pairsIn_disc.mpr ⟨h'.1, Body.pairsIn_insertCup r _ X h'.2⟩
  | .leg w r, n, X, h => by
      have h' := Body.pairsIn_leg.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.pairsIn_leg.mpr (Body.pairsIn_disc.mpr ⟨Disc.pairsIn_bend, Body.pairsIn_leg.mpr h'⟩)
      · exact Body.pairsIn_leg.mpr (Body.pairsIn_insertCup r _ X h')
end

theorem Disc.pairsIn_insertCups : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), Disc.PairsIn G Δ →
    Disc.PairsIn G (Δ.insertCups K n Xs)
  | _, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.pairsIn_insertCups _ _ Xs (Disc.pairsIn_insertCup K G Δ n X h)

theorem Body.pairsIn_append : ∀ a b : Body W A, Body.PairsIn G (a.append b) ↔ Body.PairsIn G a ∧ Body.PairsIn G b
  | .nil, b => by simp [Body.append, Body.pairsIn_nil]
  | .disc d r, b => by
      rw [Body.append, Body.pairsIn_disc, Body.pairsIn_disc, Body.pairsIn_append r b, and_assoc]
  | .leg w r, b => by
      rw [Body.append, Body.pairsIn_leg, Body.pairsIn_leg, Body.pairsIn_append r b]

end Generic

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The part of a pairing of `Y Y^∨`**: the cap of a port (a closing), or the cap of the leaves of the string `Y^∨`
(a rotation). -/
def PlusPairPiece (Y : Word) (a : Piece P) : Prop :=
  (∃ q, a.expr = CExpr.cap q) ∨ a.expr = Cat.capPorts ws (leafPorts Cat ws (WordNode.dualWord Y))

theorem plusPairPiece_rotate (Y : Word) :
    PlusPairPiece Cat ws (WordNode.dualWord Y)
      (⟨.pairing, Cat.capPorts ws (leafPorts Cat ws Y), WordNode.dualWord Y ++ Y, []⟩ : Piece P) := by
  right
  show Cat.capPorts ws (leafPorts Cat ws Y) = Cat.capPorts ws (leafPorts Cat ws (WordNode.dualWord (WordNode.dualWord Y)))
  rw [dualWord_dualWord_disc]

theorem pairsIn_wrapItems {G : Word → Piece P → Prop} : ∀ (Δ : Disc Letter (Piece P)) (l : List Item),
    Disc.PairsIn G Δ → Disc.PairsIn G (wrapItems Cat ws Δ l)
  | _, [], h => h
  | _, _ :: rest, h => pairsIn_wrapItems _ rest (Disc.pairsIn_wrap.mpr h)

theorem pairsIn_crossWraps {G : Word → Piece P → Prop} (s : Bool) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)), Disc.PairsIn G D → Disc.PairsIn G (crossWraps Cat ws s rs D)
  | [], _, hD => hD
  | _ :: rs, D, hD => Disc.pairsIn_wrap.mpr (pairsIn_crossWraps s rs D hD)

/-- The disc of a listed readout without absorbed crossings has the pairings of `PlusPairPiece`. -/
theorem pairsIn_readDisc0 (s : Bool) (k p : ℕ) (e : CExpr P.R.signature) :
    Disc.PairsIn (PlusPairPiece Cat ws) (readDisc0 Cat ws s k p e) := by
  unfold readDisc0
  first
  | exact Disc.pairsIn_local.mpr (Body.pairsIn_leg.mpr Body.pairsIn_nil)
  | exact Disc.pairsIn_pairing.mpr ⟨Or.inl ⟨_, rfl⟩, Disc.pairsIn_local.mpr (Body.pairsIn_leg.mpr Body.pairsIn_nil)⟩

theorem pairsIn_detRead (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      Disc.PairsIn (PlusPairPiece Cat ws) D
  | 0, p, j, G, D, hD => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, -, rfl⟩ := hD
      exact pairsIn_readDisc0 Cat ws s k p e
  | d + 1, p, j, G, D, hD => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, -, D', hD', rfl⟩ := hD
      exact pairsIn_crossWraps Cat ws s _ _ (pairsIn_detRead leg i s k d xz.2 j _ D' hD')

mutual
/-- **The discs of a detached tree have the pairings of `PlusPairPiece`.** -/
theorem pairsIn_detTree (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (D, j') → Disc.PairsIn (PlusPairPiece Cat ws) D
  | .equality cs, j, G, D, j', hD => by
      simp only [detTree] at hD
      exact pairsIn_detForest leg i s cs j G D j' hD
  | .crossing _ p inv c, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      exact pairsIn_crossWraps Cat ws s _ _ (pairsIn_detTree leg i s c j _ dc.1 dc.2 hdc)
  | .readout _ k p d, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, -⟩ := hD
      exact pairsIn_detRead Cat ws leg i s k d p j G D' hD'
  | .corner _, j, G, D, j', hD => by simp [detTree] at hD

theorem pairsIn_detForest (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (D, j') → Disc.PairsIn (PlusPairPiece Cat ws) D
  | .nil, j, G, D, j', hD => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD => by
      simp only [detForest] at hD
      exact pairsIn_detTree leg i s t j G D j' hD
  | .cons t (.cons t' rest), j, G, D, j', hD => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, -, tj, htj, rj, hrj, hDD⟩ := hD
      obtain ⟨rfl, -⟩ := Prod.mk.inj hDD
      exact Disc.pairsIn_local.mpr (Body.pairsIn_disc.mpr ⟨pairsIn_detForest leg i s (.cons t' rest) tj.2 G rj.1
        rj.2 hrj, Body.pairsIn_disc.mpr ⟨pairsIn_detTree leg i s t (j + 1) _ tj.1 tj.2 htj, Body.pairsIn_nil⟩⟩)
end

theorem pairsIn_detached (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) {m : Letter}
    {t : RTree} {G : List ℕ} {Δ : Disc Letter (Piece P)} (hΔ : detachedDisc Cat ws leg i m t G = some Δ) :
    Disc.PairsIn (PlusPairPiece Cat ws) Δ := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := hΔ
  exact Disc.pairsIn_local.mpr (Body.pairsIn_disc.mpr ⟨pairsIn_detTree Cat ws leg i _ t 2 G dt.1 dt.2 hdt,
    Body.pairsIn_nil⟩)

theorem pairsIn_layer {G : Word → Piece P → Prop} {p : Word} {t : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (h : Disc.PairsIn G Δ) : Disc.PairsIn G (.local p (some t) (.disc Δ .nil)) :=
  Disc.pairsIn_local.mpr (Body.pairsIn_disc.mpr ⟨h, Body.pairsIn_nil⟩)

theorem pairsIn_rotWraps {G : Word → Piece P → Prop} (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (h : Disc.PairsIn G Δ) : ∀ D, Disc.PairsIn G (rotWraps Cat ws oR oL D Δ)
  | [] => h
  | q :: D => by
      have ih := pairsIn_rotWraps oR oL Δ h D
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      exact Disc.pairsIn_wrap.mpr ih

/-- **The pairings of the family of the disc of a rotated form**: those of the family of the disc of the map, and the
pairing of `Y^∨` with `Y` by the cap of the leaves of `Y`. -/
theorem pairsIn_rotDisc (oR oL : Option (RotSide P)) (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P))
    (hJ : Disc.PairsIn (PlusPairPiece Cat ws) dJ) :
    Disc.PairsIn (PlusPairPiece Cat ws) (rotDisc Cat ws oR oL c₁ c₂ dJ) := by
  unfold rotDisc
  refine Disc.pairsIn_pairing.mpr ⟨plusPairPiece_rotate Cat ws _, ?_⟩
  have hR : Disc.PairsIn (PlusPairPiece Cat ws) (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact hJ
    | some sp => exact pairsIn_layer hJ
  have hL : Disc.PairsIn (PlusPairPiece Cat ws) (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hR
    | some sp => exact pairsIn_layer hR
  have hW := pairsIn_rotWraps Cat ws oR oL _ hL (rotPorts Cat ws c₁)
  have hIL : Disc.PairsIn (PlusPairPiece Cat ws) (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hW
    | some sp => exact pairsIn_layer hW
  cases oR with
  | none => exact hIL
  | some sp => exact pairsIn_layer hIL

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (r : Record)

theorem rotMap_pairsIn {legs : ℕ → Option (List Item × List Item)} {dJ : Option (Disc Letter (Piece P))}
    {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ)
    (hJ : ∀ Δ', dJ = some Δ' → Disc.PairsIn (PlusPairPiece Cat ws) Δ') : Disc.PairsIn (PlusPairPiece Cat ws) Δ := by
  obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, rfl, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ :=
    rotMapDisc_eq_some Cat ws leg hΔ
  exact pairsIn_rotDisc Cat ws oR oL cJ.1 cJ.2 dJ' (hJ dJ' rfl)

theorem pairsIn_of_disc {G : Word → Piece P → Prop} {np : NodeParts P} {Δ : Disc Letter (Piece P)}
    (hd : np.disc = some Δ) (hb : np.body = some (.disc Δ .nil)) (h : Disc.PairsIn G Δ) :
    (∀ Δ', np.disc = some Δ' → Disc.PairsIn G Δ') ∧ (∀ b, np.body = some b → Body.PairsIn G b) := by
  refine ⟨fun Δ' e => ?_, fun b e => ?_⟩
  · rw [hd] at e; cases e; exact h
  · rw [hb] at e; cases e; exact Body.pairsIn_disc.mpr ⟨h, Body.pairsIn_nil⟩

theorem pairsIn_compParts {G : Word → Piece P → Prop} {na nm : NodeParts P}
    (hm : ∀ b, nm.body = some b → Body.PairsIn G b) :
    (∀ Δ, (compParts Cat ws na nm).disc = some Δ → Disc.PairsIn G Δ) ∧
      (∀ b, (compParts Cat ws na nm).body = some b → Body.PairsIn G b) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs with h1
    · exact pairsIn_of_disc rfl rfl (Disc.pairsIn_local.mpr (hm b hb))
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem pairsIn_regroupParts {G : Word → Piece P → Prop} {na nb : NodeParts P} {T : Option (List Item)}
    (ha : ∀ Δ, na.disc = some Δ → Disc.PairsIn G Δ)
    (hb : ∀ b, nb.body = some b → Body.PairsIn G b) :
    (∀ Δ, (regroupParts Cat ws na nb T).disc = some Δ → Disc.PairsIn G Δ) ∧
      (∀ b, (regroupParts Cat ws na nb T).body = some b → Body.PairsIn G b) := by
  unfold regroupParts
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases T with _ | T <;>
    try exact pairsIn_compParts Cat ws hb
  dsimp only
  split_ifs with h0
  · exact pairsIn_of_disc rfl rfl (ha Δ hd)
  · exact pairsIn_compParts Cat ws hb

/-- **The pairings of the family** (Lemma 14.43): every pairing of the family of the disc of a node, and of the discs
of a construction (C1) that a node puts in, pairs its string `Y Y^∨` by the cap of a port or by the cap of the leaves
of `Y^∨`. -/
theorem Record.familyPairs : ∀ i, i < r.exprs.length →
    (∀ Δ, (Record.partsAt Cat leg K r i).disc = some Δ → Disc.PairsIn (PlusPairPiece Cat r.program) Δ) ∧
    (∀ b, (Record.partsAt Cat leg K r i).body = some b → Body.PairsIn (PlusPairPiece Cat r.program) b) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have IH : ∀ a, a < i → (∀ Δ, (Record.partsAt Cat leg K r a).disc = some Δ →
      Disc.PairsIn (PlusPairPiece Cat r.program) Δ) ∧
      (∀ b, (Record.partsAt Cat leg K r a).body = some b → Body.PairsIn (PlusPairPiece Cat r.program) b) :=
    fun a ha => ih a ha (by omega)
  have envDisc : ∀ a, ∀ Δ, (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩).disc = some Δ →
      Disc.PairsIn (PlusPairPiece Cat r.program) Δ := by
    intro a Δ e
    by_cases ha : a < i
    · simp only [ha, ↓reduceIte] at e; exact (IH a ha).1 Δ e
    · simp only [ha, ↓reduceIte] at e; cases e
  have envBody : ∀ a, ∀ b, (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩).body = some b →
      Body.PairsIn (PlusPairPiece Cat r.program) b := by
    intro a b e
    by_cases ha : a < i
    · simp only [ha, ↓reduceIte] at e; exact (IH a ha).2 b e
    · simp only [ha, ↓reduceIte] at e; cases e
  rw [partsAt_eq Cat leg K r i hi]
  generalize r.exprs[i] = e
  cases e with
  | fixed t s g =>
      simp only [nodeParts]
      split
      · exact pairsIn_of_disc rfl rfl (Disc.pairsIn_local.mpr (Body.pairsIn_leg.mpr Body.pairsIn_nil))
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | fixedMap t s g =>
      simp only [nodeParts]
      split
      · exact pairsIn_of_disc rfl rfl (Disc.pairsIn_local.mpr (Body.pairsIn_leg.mpr Body.pairsIn_nil))
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | cup p =>
      simp only [nodeParts]
      exact ⟨(fun Δ e => by cases e; exact Disc.pairsIn_bend),
        (fun b e => by cases e; exact Body.pairsIn_disc.mpr ⟨Disc.pairsIn_bend, Body.pairsIn_nil⟩)⟩
  | ident p =>
      simp only [nodeParts]
      exact ⟨(fun _ e => by cases e), (fun b e => by cases e; exact Body.pairsIn_leg.mpr Body.pairsIn_nil)⟩
  | scalar c0 a =>
      simp only [nodeParts]
      by_cases ha : a < i
      · simp only [ha, ↓reduceIte]; exact IH a ha
      · simp only [ha, ↓reduceIte]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | juxt a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        exact Disc.pairsIn_junction (envDisc a da hda) (envDisc b db hdb)
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        exact (Body.pairsIn_append _ ba bb').mpr ⟨envBody a ba hba, envBody b bb' hbb⟩
  | mtensor a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        exact Disc.pairsIn_junction (envDisc a da hda) (envDisc b db hdb)
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        exact (Body.pairsIn_append _ ba bb').mpr ⟨envBody a ba hba, envBody b bb' hbb⟩
  | placeCup p a n =>
      simp only [nodeParts]
      split
      · refine ⟨fun Δ e => ?_, fun b e => ?_⟩
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨da, hda, rfl⟩ := e
          exact Disc.pairsIn_insertCups _ _ da _ _ (envDisc a da hda)
        · simp only [Option.map_eq_some_iff] at e
          obtain ⟨da, hda, rfl⟩ := e
          exact Body.pairsIn_disc.mpr ⟨Disc.pairsIn_insertCups _ _ da _ _ (envDisc a da hda), Body.pairsIn_nil⟩
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotate a k =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        exact pairsIn_of_disc rfl rfl (Disc.pairsIn_pairing.mpr ⟨plusPairPiece_rotate Cat r.program _,
          pairsIn_wrapItems Cat r.program da c.1 (envDisc a da hda)⟩)
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | close a n p =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        exact pairsIn_of_disc rfl rfl (Disc.pairsIn_pairing.mpr ⟨Or.inl ⟨_, rfl⟩, envDisc a da hda⟩)
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | bend a k =>
      simp only [nodeParts]
      split
      · rename_i da c hda hc
        exact pairsIn_of_disc rfl rfl (Disc.pairsIn_local.mpr (Body.pairsIn_leg.mpr
          (Body.pairsIn_disc.mpr ⟨envDisc a da hda, Body.pairsIn_nil⟩)))
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | apply mm a =>
      simp only [nodeParts]
      exact pairsIn_compParts Cat r.program (envBody mm)
  | mcomp a mm =>
      simp only [nodeParts]
      exact pairsIn_regroupParts Cat r.program (envDisc a) (envBody mm)
  | transport _ _ _ => simp only [nodeParts]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | detached t w =>
      simp only [nodeParts]
      split
      · split
        · next Δ hΔ => exact pairsIn_of_disc rfl rfl (pairsIn_detached Cat r.program leg i hΔ)
        · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotMap tR tL j k =>
      simp only [nodeParts]
      split
      · next Δ hΔ => exact pairsIn_of_disc rfl rfl (rotMap_pairsIn Cat r.program leg K hΔ (envDisc j))
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩

end SymPlGH.Paper.Section14Composite
