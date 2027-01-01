module

public import SymPlGH.Paper.Section14CompositeNodesValid

/-!
# The ports of the family of discs (Section 14.10, Lemma 14.43, 'A port is bounded')

Every disc of the family of the disc of a node of the expressions has the empty port or the port of the disc of
a node: the string of the letters of the source items of that node (`Record.familyPorts`). The discs that the
constructions add inside, the discs of bends, the wraps of a rotation and the discs that join a cup placed in a
front, have the empty port or the port of a disc of the family already there (`Disc.portsIn_insertCup`,
`portsIn_wrapItems`). In the disc of the map of a rotated form the ports between its inclusions, its wraps and the
adjoints of its inclusions are bounded ports, at most four colour wires and one displacement wire
(`rotDisc_ports_bounded`, `rotMap_portsIn`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

section Generic

variable {W A : Type} (K : Kinds W A) (Q : List W → Prop)

/-- Every disc of the family of a disc has a port with the property `Q`. -/
def Disc.PortsIn (Δ : Disc W A) : Prop := ∀ e ∈ Δ.family, Q e.1.port

/-- Every disc of the families of the discs of a construction (C1) has a port with the property `Q`. -/
def Body.PortsIn (b : Body W A) : Prop := ∀ e ∈ b.family, Q e.1.port

variable {Q}

theorem portsIn_map {l : List (Disc W A × List Step)} {f : List Step → List Step}
    (h : ∀ e ∈ l, Q e.1.port) : ∀ e ∈ l.map (fun e => (e.1, f e.2)), Q e.1.port := by
  intro e he
  simp only [List.mem_map] at he
  obtain ⟨e', h', rfl⟩ := he
  exact h e' h'

theorem portsIn_of_map {l : List (Disc W A × List Step)} {f : List Step → List Step}
    (h : ∀ e ∈ l.map (fun e => (e.1, f e.2)), Q e.1.port) : ∀ e ∈ l, Q e.1.port :=
  fun e he => h (e.1, f e.2) (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem Body.portsIn_nil : Body.PortsIn Q (.nil : Body W A) := fun e he => by simp [Body.family] at he

theorem Body.portsIn_disc {d : Disc W A} {r : Body W A} :
    Body.PortsIn Q (.disc d r) ↔ Disc.PortsIn Q d ∧ Body.PortsIn Q r := by
  unfold Body.PortsIn Disc.PortsIn
  simp only [Body.family, List.mem_append]
  exact ⟨fun h => ⟨portsIn_of_map fun e he => h e (Or.inl he), portsIn_of_map fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (portsIn_map h.1 e) (portsIn_map h.2 e)⟩

theorem Body.portsIn_leg {w : List W} {r : Body W A} : Body.PortsIn Q (.leg w r) ↔ Body.PortsIn Q r := by
  unfold Body.PortsIn
  simp only [Body.family]
  exact ⟨portsIn_of_map, portsIn_map⟩

theorem Disc.portsIn_local {p : List W} {lam : Option (Term W A)} {b : Body W A} :
    Disc.PortsIn Q (.local p lam b) ↔ Q p ∧ Body.PortsIn Q b := by
  unfold Disc.PortsIn Body.PortsIn
  cases lam with
  | none =>
      simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.port]
  | some l =>
      simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.port]
      exact and_congr_right fun _ => ⟨portsIn_of_map, portsIn_map⟩

theorem Disc.portsIn_wrap {p X : List W} {chi : Term W A} {d : Disc W A} :
    Disc.PortsIn Q (.wrap p X chi d) ↔ Q p ∧ Disc.PortsIn Q d := by
  unfold Disc.PortsIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.port]
  exact and_congr_right fun _ => ⟨portsIn_of_map, portsIn_map⟩

theorem Disc.portsIn_bend {X : List W} : Disc.PortsIn Q (.bend X : Disc W A) ↔ Q [] := by
  unfold Disc.PortsIn
  simp [Disc.family, Disc.port]

theorem Disc.self_mem_family (Δ : Disc W A) : (Δ, []) ∈ Δ.family := by
  cases Δ with
  | «local» p lam b => cases lam <;> simp [Disc.family]
  | _ => simp [Disc.family]

theorem Disc.PortsIn.port {Δ : Disc W A} (h : Disc.PortsIn Q Δ) : Q Δ.port := h _ (Disc.self_mem_family Δ)

theorem Disc.portsIn_pairing {d : Disc W A} {L Y R : List W} {pp : A} :
    Disc.PortsIn Q (.pairing d L Y R pp) ↔ Disc.PortsIn Q d := by
  unfold Disc.PortsIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.port]
  exact ⟨fun h => portsIn_of_map h.2, fun h => ⟨Disc.PortsIn.port h, portsIn_map h⟩⟩

theorem Disc.portsIn_bendFront {q X : List W} {d : Disc W A} :
    Disc.PortsIn Q (.bendFront q d X) ↔ Q q ∧ Disc.PortsIn Q d := by
  unfold Disc.PortsIn
  simp only [Disc.family, List.mem_cons, forall_eq_or_imp, Disc.port]
  exact and_congr_right fun _ => ⟨portsIn_of_map (f := fun p => Step.compR :: Step.tens_l :: p),
    portsIn_map (f := fun p => Step.compR :: Step.tens_l :: p)⟩

variable (Q)

mutual
/-- **A cup placed in a front** keeps the ports of the family: the discs that it adds have the empty port or the
port of a disc of the family. -/
theorem Disc.portsIn_insertCup (h0 : Q []) : ∀ (Δ : Disc W A) (n : ℕ) (X : List W), Disc.PortsIn Q Δ →
    Disc.PortsIn Q (Δ.insertCup K n X)
  | .local p lam b, n, X, h => by
      have hp := Disc.PortsIn.port h
      unfold Disc.insertCup
      split_ifs
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0,
          Body.portsIn_disc.mpr ⟨h, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨h,
          Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_insertCup h0 b n X (Disc.portsIn_local.mp h).2⟩
  | .wrap p Y chi d, n, X, h => by
      have hp := Disc.PortsIn.port h
      unfold Disc.insertCup
      split_ifs
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0,
          Body.portsIn_disc.mpr ⟨h, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨h,
          Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_wrap.mpr ⟨hp, Disc.portsIn_insertCup h0 d _ X (Disc.portsIn_wrap.mp h).2⟩
  | .bend Y, n, X, h => by
      unfold Disc.insertCup
      split_ifs
      · exact Disc.portsIn_local.mpr ⟨h0, Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0,
          Body.portsIn_disc.mpr ⟨h, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_local.mpr ⟨h0, Body.portsIn_disc.mpr ⟨h,
          Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_wrap.mpr ⟨h0, Disc.portsIn_bend.mpr h0⟩
  | .pairing d L Y R pp, n, X, h => by
      have hd := Disc.portsIn_pairing.mp h
      have hp := Disc.PortsIn.port hd
      unfold Disc.insertCup
      split_ifs
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0,
          Body.portsIn_disc.mpr ⟨h, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨h,
          Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_pairing.mpr (Disc.portsIn_insertCup h0 d n X hd)
      · exact Disc.portsIn_pairing.mpr (Disc.portsIn_insertCup h0 d _ X hd)
  | .bendFront q d Y, n, X, h => by
      have hp := Disc.PortsIn.port h
      unfold Disc.insertCup
      split_ifs
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0,
          Body.portsIn_disc.mpr ⟨h, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨h,
          Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_nil⟩⟩⟩
      · exact Disc.portsIn_bendFront.mpr ⟨hp, Disc.portsIn_insertCup h0 d n X (Disc.portsIn_bendFront.mp h).2⟩

theorem Body.portsIn_insertCup (h0 : Q []) : ∀ (b : Body W A) (n : ℕ) (X : List W), Body.PortsIn Q b →
    Body.PortsIn Q (b.insertCup K n X)
  | .nil, _, X, _ => by
      unfold Body.insertCup
      exact Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_nil⟩
  | .disc d r, n, X, h => by
      have h' := Body.portsIn_disc.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.portsIn_disc.mpr ⟨Disc.portsIn_insertCup h0 d n X h'.1, h'.2⟩
      · exact Body.portsIn_disc.mpr ⟨h'.1, Body.portsIn_insertCup h0 r _ X h'.2⟩
  | .leg w r, n, X, h => by
      have h' := Body.portsIn_leg.mp h
      unfold Body.insertCup
      split_ifs
      · exact Body.portsIn_leg.mpr (Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_leg.mpr h'⟩)
      · exact Body.portsIn_leg.mpr (Body.portsIn_insertCup h0 r _ X h')
end

theorem Disc.portsIn_insertCups (h0 : Q []) : ∀ (Δ : Disc W A) (n : ℕ) (Xs : List (List W)), Disc.PortsIn Q Δ →
    Disc.PortsIn Q (Δ.insertCups K n Xs)
  | Δ, _, [], h => h
  | Δ, n, X :: Xs, h => Disc.portsIn_insertCups h0 _ _ Xs (Disc.portsIn_insertCup K Q h0 Δ n X h)

theorem Body.portsIn_append : ∀ a b : Body W A, Body.PortsIn Q (a.append b) ↔ Body.PortsIn Q a ∧ Body.PortsIn Q b
  | .nil, b => by simp [Body.append, Body.portsIn_nil]
  | .disc d r, b => by
      rw [Body.append, Body.portsIn_disc, Body.portsIn_disc, Body.portsIn_append r b, and_assoc]
  | .leg w r, b => by
      rw [Body.append, Body.portsIn_leg, Body.portsIn_leg, Body.portsIn_append r b]

end Generic

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem portsIn_wrapItems {Q : Word → Prop} (h0 : Q []) : ∀ (Δ : Disc Letter (Piece P)) (l : List Item),
    Disc.PortsIn Q Δ → Disc.PortsIn Q (wrapItems Cat ws Δ l)
  | _, [], h => h
  | Δ, _ :: rest, h => portsIn_wrapItems h0 _ rest (Disc.portsIn_wrap.mpr ⟨h0, h⟩)

theorem portsIn_crossWraps {Q : Word → Prop} (s : Bool) (hQ : Q (detPort Cat s)) :
    ∀ (rs : List (ℕ × Bool)) (D : Disc Letter (Piece P)), Disc.PortsIn Q D → Disc.PortsIn Q (crossWraps Cat ws s rs D)
  | [], D, hD => hD
  | r :: rs, D, hD => Disc.portsIn_wrap.mpr ⟨hQ, portsIn_crossWraps s hQ rs D hD⟩

theorem portsIn_detRead {Q : Word → Prop} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)
    (k : ℕ) (hQ : Q (detPort Cat s)) :
    ∀ (d p j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)), detRead Cat ws leg i s k d p j G = some D →
      Disc.PortsIn Q D
  | 0, p, j, G, D, hD => by
      simp only [detRead, Option.map_eq_some_iff] at hD
      obtain ⟨e, -, rfl⟩ := hD
      exact Disc.portsIn_local.mpr ⟨hQ, Body.portsIn_leg.mpr Body.portsIn_nil⟩
  | d + 1, p, j, G, D, hD => by
      simp only [detRead, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨xz, -, D', hD', rfl⟩ := hD
      exact portsIn_crossWraps Cat ws s hQ _ _ (portsIn_detRead leg i s k hQ d xz.2 j _ D' hD')

mutual
/-- **The discs of a detached tree have the port `A^∨ A A`.** -/
theorem portsIn_detTree {Q : Word → Prop} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)
    (hQ : Q (detPort Cat s)) :
    ∀ (t : RTree) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detTree Cat ws leg i s t j G = some (D, j') → Disc.PortsIn Q D
  | .equality cs, j, G, D, j', hD => by
      simp only [detTree] at hD
      exact portsIn_detForest leg i s hQ cs j G D j' hD
  | .crossing _ p inv c, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff] at hD
      obtain ⟨dc, hdc, hdd⟩ := hD
      obtain ⟨rfl, -⟩ := Prod.mk.inj hdd
      exact portsIn_crossWraps Cat ws s hQ _ _ (portsIn_detTree leg i s hQ c j _ dc.1 dc.2 hdc)
  | .readout _ k p d, j, G, D, j', hD => by
      simp only [detTree, Option.map_eq_some_iff, Prod.mk.injEq] at hD
      obtain ⟨D', hD', rfl, -⟩ := hD
      exact portsIn_detRead Cat ws leg i s k hQ d p j G D' hD'
  | .corner _, j, G, D, j', hD => by simp [detTree] at hD

theorem portsIn_detForest {Q : Word → Prop} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) (s : Bool)
    (hQ : Q (detPort Cat s)) :
    ∀ (cs : RForest) (j : ℕ) (G : List ℕ) (D : Disc Letter (Piece P)) (j' : ℕ),
      detForest Cat ws leg i s cs j G = some (D, j') → Disc.PortsIn Q D
  | .nil, j, G, D, j', hD => by simp [detForest] at hD
  | .cons t .nil, j, G, D, j', hD => by
      simp only [detForest] at hD
      exact portsIn_detTree leg i s hQ t j G D j' hD
  | .cons t (.cons t' rest), j, G, D, j', hD => by
      simp only [detForest, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hD
      obtain ⟨dup, -, tj, htj, rj, hrj, hDD⟩ := hD
      obtain ⟨rfl, -⟩ := Prod.mk.inj hDD
      exact Disc.portsIn_local.mpr ⟨hQ, Body.portsIn_disc.mpr ⟨portsIn_detForest leg i s hQ (.cons t' rest) tj.2 G rj.1
        rj.2 hrj, Body.portsIn_disc.mpr ⟨portsIn_detTree leg i s hQ t (j + 1) _ tj.1 tj.2 htj, Body.portsIn_nil⟩⟩⟩
end

theorem portsIn_detached {Q : Word → Prop} (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (i : ℕ) {m : Letter}
    {t : RTree} {G : List ℕ} {Δ : Disc Letter (Piece P)} (hΔ : detachedDisc Cat ws leg i m t G = some Δ)
    (hQ : Q (detPort Cat (Cat.side m))) (hm : Q (Cat.wl m)) : Disc.PortsIn Q Δ := by
  simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hΔ
  obtain ⟨incl, -, one, -, dt, hdt, two, -, rfl⟩ := hΔ
  exact Disc.portsIn_local.mpr ⟨hm, Body.portsIn_disc.mpr ⟨portsIn_detTree Cat ws leg i _ hQ t 2 G dt.1 dt.2 hdt,
    Body.portsIn_nil⟩⟩

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit) (r : Record)

theorem portsIn_of_disc {Q : Word → Prop} {np : NodeParts P} {Δ : Disc Letter (Piece P)} (hd : np.disc = some Δ)
    (hb : np.body = some (.disc Δ .nil)) (h : Disc.PortsIn Q Δ) :
    (∀ Δ', np.disc = some Δ' → Disc.PortsIn Q Δ') ∧ (∀ b, np.body = some b → Body.PortsIn Q b) := by
  refine ⟨fun Δ' e => ?_, fun b e => ?_⟩
  · rw [hd] at e; cases e; exact h
  · rw [hb] at e; cases e; exact Body.portsIn_disc.mpr ⟨h, Body.portsIn_nil⟩

/-- A part of a port that is one colour wire. -/
def ColourPart (q : Word) : Prop := ∃ s c, q = [Cat.colourLetter s c]

open Classical in
/-- **A bounded port**: a string of colour wires and displacement wires, at most four of each. -/
def PortWires (p : Word) : Prop :=
  ∃ parts : List Word, p = parts.flatten ∧
    (∀ q ∈ parts, ColourPart Cat q ∨ ∃ w, q = Cat.wl (K.wire w)) ∧
    parts.countP (fun q => decide (ColourPart Cat q)) ≤ 4 ∧ parts.countP (fun q => !decide (ColourPart Cat q)) ≤ 4

theorem portWires_nil : PortWires Cat K [] := ⟨[], rfl, by simp, by simp, by simp⟩

/-! ## The ports of the disc of the map of a rotated form -/

theorem portsIn_layer {Q : Word → Prop} {p : Word} {t : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (hp : Q p) (h : Disc.PortsIn Q Δ) : Disc.PortsIn Q (.local p (some t) (.disc Δ .nil)) :=
  Disc.portsIn_local.mpr ⟨hp, Body.portsIn_disc.mpr ⟨h, Body.portsIn_nil⟩⟩

theorem portsIn_rotWraps {Q : Word → Prop} (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (hp : Q (rotSideColours Cat oR ++ rotSideColours Cat oL)) (h : Disc.PortsIn Q Δ) :
    ∀ D, Disc.PortsIn Q (rotWraps Cat ws oR oL D Δ)
  | [] => h
  | q :: D => by
      have ih := portsIn_rotWraps oR oL Δ hp h D
      simp only [rotWraps, List.foldr_cons] at ih ⊢
      exact Disc.portsIn_wrap.mpr ⟨hp, ih⟩

/-- **The ports of the family of the disc of a rotated form**: those of the family of the disc of the map, the wires
of the two sides, the colour wires of the right side with the wire of the left side or of its target, and the colour
wires of the two sides. -/
theorem portsIn_rotDisc {Q : Word → Prop} (oR oL : Option (RotSide P)) (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P))
    (h0 : Q (sideSrc oR ++ sideSrc oL)) (h1 : Q (rotSideColours Cat oR ++ sideSrc oL))
    (h2 : Q (rotSideColours Cat oR ++ rotSideColours Cat oL)) (h3 : Q (rotSideColours Cat oR ++ sideTgt oL))
    (hJ : Disc.PortsIn Q dJ) : Disc.PortsIn Q (rotDisc Cat ws oR oL c₁ c₂ dJ) := by
  unfold rotDisc
  refine Disc.portsIn_pairing.mpr ?_
  have hR : Disc.PortsIn Q (adjR Cat oR oL dJ) := by
    cases oR with
    | none => exact hJ
    | some sp => exact portsIn_layer h3 hJ
  have hL : Disc.PortsIn Q (adjL Cat oR oL (adjR Cat oR oL dJ)) := by
    cases oL with
    | none => exact hR
    | some sp => exact portsIn_layer h2 hR
  have hW := portsIn_rotWraps Cat ws oR oL _ h2 hL (rotPorts Cat ws c₁)
  have hIL : Disc.PortsIn Q (inclL Cat oR oL (rotWraps Cat ws oR oL (rotPorts Cat ws c₁)
      (adjL Cat oR oL (adjR Cat oR oL dJ)))) := by
    cases oL with
    | none => exact hW
    | some sp => exact portsIn_layer h1 hW
  cases oR with
  | none => exact hIL
  | some sp => exact portsIn_layer h0 hIL

open Classical in
theorem portWires_of_parts (parts : List Word) (hl : parts.length ≤ 4)
    (h : ∀ q ∈ parts, ColourPart Cat q ∨ ∃ w, q = Cat.wl (K.wire w)) : PortWires Cat K parts.flatten :=
  ⟨parts, rfl, h, List.countP_le_length.trans hl, List.countP_le_length.trans hl⟩

/-- The colour wires of a side as parts of a port. -/
def sideParts : Option (RotSide P) → List Word
  | none => []
  | some sp => [[Cat.colourLetter sp.side true], [Cat.colourLetter sp.side false]]

theorem sideParts_flatten : ∀ o : Option (RotSide P), (sideParts Cat o).flatten = rotSideColours Cat o
  | none => rfl
  | some _ => rfl

theorem sideParts_length : ∀ o : Option (RotSide P), (sideParts Cat o).length ≤ 2
  | none => by simp [sideParts]
  | some _ => by simp [sideParts]

theorem sideParts_colour : ∀ (o : Option (RotSide P)), ∀ q ∈ sideParts Cat o, ColourPart Cat q
  | none, q, h => by simp [sideParts] at h
  | some sp, q, h => by
      simp only [sideParts, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨sp.side, true, rfl⟩
      · exact ⟨sp.side, false, rfl⟩

theorem portWires_colours_wire (oR : Option (RotSide P)) (u : Word) (hu : u = [] ∨ ∃ w, u = Cat.wl (K.wire w)) :
    PortWires Cat K (rotSideColours Cat oR ++ u) := by
  by_cases h0 : u = []
  · subst h0
    have := portWires_of_parts Cat K (sideParts Cat oR) ((sideParts_length Cat oR).trans (by omega))
      fun q hq => Or.inl (sideParts_colour Cat oR q hq)
    simpa [sideParts_flatten] using this
  · obtain ⟨w, hw⟩ := hu.resolve_left h0
    have := portWires_of_parts Cat K (sideParts Cat oR ++ [u])
      (by simp only [List.length_append, List.length_singleton]; have := sideParts_length Cat oR; omega)
      fun q hq => by
        rcases List.mem_append.mp hq with h | h
        · exact Or.inl (sideParts_colour Cat oR q h)
        · simp only [List.mem_singleton] at h; exact Or.inr ⟨w, h.trans hw⟩
    simpa [sideParts_flatten] using this

theorem sideSrc_wire : ∀ o : Option (RotSide P), SideWires Cat K o → sideSrc o = [] ∨ ∃ w, sideSrc o = Cat.wl (K.wire w)
  | none, _ => Or.inl rfl
  | some _, h => Or.inr h.1

theorem sideTgt_wire : ∀ o : Option (RotSide P), SideWires Cat K o → sideTgt o = [] ∨ ∃ w, sideTgt o = Cat.wl (K.wire w)
  | none, _ => Or.inl rfl
  | some _, h => Or.inr h.2

/-- **The new ports of the disc of a rotated form are bounded**: the colour wires of the right side with the wire of
the left side or of its target, and the colour wires of the two sides. -/
theorem rotDisc_ports_bounded (oR oL : Option (RotSide P)) (hL : SideWires Cat K oL) :
    PortWires Cat K (rotSideColours Cat oR ++ sideSrc oL) ∧
      PortWires Cat K (rotSideColours Cat oR ++ rotSideColours Cat oL) ∧
      PortWires Cat K (rotSideColours Cat oR ++ sideTgt oL) := by
  refine ⟨portWires_colours_wire Cat K oR _ (sideSrc_wire Cat K oL hL), ?_,
    portWires_colours_wire Cat K oR _ (sideTgt_wire Cat K oL hL)⟩
  have := portWires_of_parts Cat K (sideParts Cat oR ++ sideParts Cat oL)
    (by simp only [List.length_append]; have := sideParts_length Cat oR; have := sideParts_length Cat oL; omega)
    fun q hq => by
      rcases List.mem_append.mp hq with h | h
      · exact Or.inl (sideParts_colour Cat oR q h)
      · exact Or.inl (sideParts_colour Cat oL q h)
  simpa [sideParts_flatten] using this

/-- **The ports of the family of the disc of a rotated form** (Lemma 14.43, 'A port is bounded'): for a property of
ports that holds at the port of the disc, at every bounded port and throughout the family of the disc of the map. -/
theorem rotMap_portsIn {legs : ℕ → Option (List Item × List Item)} {dJ : Option (Disc Letter (Piece P))}
    {i tR tL j k : ℕ} {Δ : Disc Letter (Piece P)} {Q : Word → Prop}
    (hΔ : rotMapDisc Cat ws leg K legs dJ i tR tL j k = some Δ) (hown : Q Δ.port)
    (hpw : ∀ p, PortWires Cat K p → Q p) (hJ : ∀ Δ', dJ = some Δ' → Disc.PortsIn Q Δ') : Disc.PortsIn Q Δ := by
  obtain ⟨dJ', lR, lL, lJ, cJ, cR, cL, cLt, cRt, oR, oL, rfl, -, -, -, -, -, -, -, -, -, sR, sL, rfl⟩ :=
    rotMapDisc_eq_some Cat ws leg hΔ
  obtain ⟨b1, b2, b3⟩ := rotDisc_ports_bounded Cat K oR oL sL.ok.2.1
  rw [rotDisc_port] at hown
  exact portsIn_rotDisc Cat ws oR oL cJ.1 cJ.2 dJ' hown (hpw _ b1) (hpw _ b2) (hpw _ b3) (hJ dJ' rfl)

/-- **The port of a disc of the family**: the empty port, the port of the disc of a subtree of a detached tree or a
bounded port, or the port of the disc of a node. -/
def Record.NodePort (p : Word) : Prop :=
  p = [] ∨ ((∃ s, p = detPort Cat s) ∨ PortWires Cat K p) ∨
    ∃ j Δ, (Record.partsAt Cat leg K r j).disc = some Δ ∧ p = Δ.port

theorem portsIn_compParts {Q : Word → Prop} {na nm : NodeParts P}
    (hs : ∀ Δ, (compParts Cat ws na nm).disc = some Δ → Q Δ.port)
    (hm : ∀ b, nm.body = some b → Body.PortsIn Q b) :
    (∀ Δ, (compParts Cat ws na nm).disc = some Δ → Disc.PortsIn Q Δ) ∧
      (∀ b, (compParts Cat ws na nm).body = some b → Body.PortsIn Q b) := by
  unfold compParts at hs ⊢
  split
  · rename_i l b hl hb
    split_ifs with h1
    · simp only [hl, hb, discParts, if_pos h1] at hs
      exact portsIn_of_disc rfl rfl (Disc.portsIn_local.mpr ⟨hs _ rfl, hm b hb⟩)
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩

theorem portsIn_regroupParts {Q : Word → Prop} {na nb : NodeParts P} {T : Option (List Item)}
    (hs : ∀ Δ, (regroupParts Cat ws na nb T).disc = some Δ → Q Δ.port)
    (ha : ∀ Δ, na.disc = some Δ → Disc.PortsIn Q Δ)
    (hb : ∀ b, nb.body = some b → Body.PortsIn Q b) :
    (∀ Δ, (regroupParts Cat ws na nb T).disc = some Δ → Disc.PortsIn Q Δ) ∧
      (∀ b, (regroupParts Cat ws na nb T).body = some b → Body.PortsIn Q b) := by
  unfold regroupParts at hs ⊢
  rcases hd : na.disc with _ | Δ <;> rcases hp : nb.port with _ | t <;> rcases T with _ | T <;>
    simp only [hd, hp] at hs ⊢ <;> try exact portsIn_compParts Cat ws hs hb
  split_ifs at hs ⊢ with h0
  · exact portsIn_of_disc rfl rfl (ha Δ hd)
  · exact portsIn_compParts Cat ws hs hb

/-- **The ports of the family** (Lemma 14.43, 'A port is bounded'): every disc of the family of the disc of a node,
and of the discs of a construction (C1) that a node puts in, has the empty port, the port of the disc of a subtree of a
detached tree, a bounded port, or the port of the disc of a node. -/
theorem Record.familyPorts : ∀ i, i < r.exprs.length →
    (∀ Δ, (Record.partsAt Cat leg K r i).disc = some Δ → Disc.PortsIn (Record.NodePort Cat leg K r) Δ) ∧
    (∀ b, (Record.partsAt Cat leg K r i).body = some b → Body.PortsIn (Record.NodePort Cat leg K r) b) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have h0 : Record.NodePort Cat leg K r [] := Or.inl rfl
  have hs : ∀ Δ, (Record.partsAt Cat leg K r i).disc = some Δ → Record.NodePort Cat leg K r Δ.port :=
    fun Δ h => Or.inr (Or.inr ⟨i, Δ, h, rfl⟩)
  have IH : ∀ a, a < i → (∀ Δ, (Record.partsAt Cat leg K r a).disc = some Δ →
      Disc.PortsIn (Record.NodePort Cat leg K r) Δ) ∧
      (∀ b, (Record.partsAt Cat leg K r a).body = some b → Body.PortsIn (Record.NodePort Cat leg K r) b) :=
    fun a ha => ih a ha (by omega)
  have envDisc : ∀ a, ∀ Δ, (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩).disc = some Δ →
      Disc.PortsIn (Record.NodePort Cat leg K r) Δ := by
    intro a Δ e
    by_cases ha : a < i
    · rw [if_pos ha] at e; exact (IH a ha).1 Δ e
    · rw [if_neg ha] at e; cases e
  have envBody : ∀ a, ∀ b, (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩).body = some b →
      Body.PortsIn (Record.NodePort Cat leg K r) b := by
    intro a b e
    by_cases ha : a < i
    · rw [if_pos ha] at e; exact (IH a ha).2 b e
    · rw [if_neg ha] at e; cases e
  rw [partsAt_eq Cat leg K r i hi] at hs ⊢
  generalize r.exprs[i] = e at hs
  cases e with
  | fixed t s g =>
      simp only [nodeParts] at hs ⊢
      split
      · next x hx =>
        simp only [hx, localParts] at hs
        have hq := hs _ rfl
        exact portsIn_of_disc rfl rfl (Disc.portsIn_local.mpr ⟨hq, Body.portsIn_leg.mpr Body.portsIn_nil⟩)
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | fixedMap t s g =>
      simp only [nodeParts] at hs ⊢
      split
      · next x hx =>
        simp only [hx, localParts] at hs
        have hq := hs _ rfl
        exact portsIn_of_disc rfl rfl (Disc.portsIn_local.mpr ⟨hq, Body.portsIn_leg.mpr Body.portsIn_nil⟩)
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | cup p =>
      simp only [nodeParts]
      exact ⟨(fun Δ e => by cases e; exact Disc.portsIn_bend.mpr h0),
        (fun b e => by cases e; exact Body.portsIn_disc.mpr ⟨Disc.portsIn_bend.mpr h0, Body.portsIn_nil⟩)⟩
  | ident p =>
      simp only [nodeParts]
      exact ⟨(fun _ e => by cases e), (fun b e => by cases e; exact Body.portsIn_leg.mpr Body.portsIn_nil)⟩
  | scalar c0 a =>
      simp only [nodeParts] at hs ⊢
      by_cases ha : a < i
      · simp only [if_pos ha]; exact IH a ha
      · simp only [if_neg ha]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | juxt a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
      · have hq := hs Δ e
        simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hda; rw [if_pos hb] at hdb
            exact Disc.portsIn_local.mpr ⟨hq, Body.portsIn_disc.mpr ⟨(IH a ha).1 da hda,
              Body.portsIn_disc.mpr ⟨(IH b hb).1 db hdb, Body.portsIn_nil⟩⟩⟩
          · rw [if_neg hb] at hdb; cases hdb
        · rw [if_neg ha] at hda; cases hda
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hba; rw [if_pos hb] at hbb
            exact (Body.portsIn_append _ ba bb').mpr ⟨(IH a ha).2 ba hba, (IH b hb).2 bb' hbb⟩
          · rw [if_neg hb] at hbb; cases hbb
        · rw [if_neg ha] at hba; cases hba
  | mtensor a b =>
      refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
      · have hq := hs Δ e
        simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨da, hda, db, hdb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hda; rw [if_pos hb] at hdb
            exact Disc.portsIn_local.mpr ⟨hq, Body.portsIn_disc.mpr ⟨(IH a ha).1 da hda,
              Body.portsIn_disc.mpr ⟨(IH b hb).1 db hdb, Body.portsIn_nil⟩⟩⟩
          · rw [if_neg hb] at hdb; cases hdb
        · rw [if_neg ha] at hda; cases hda
      · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
        obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
        by_cases ha : a < i
        · by_cases hb : b < i
          · rw [if_pos ha] at hba; rw [if_pos hb] at hbb
            exact (Body.portsIn_append _ ba bb').mpr ⟨(IH a ha).2 ba hba, (IH b hb).2 bb' hbb⟩
          · rw [if_neg hb] at hbb; cases hbb
        · rw [if_neg ha] at hba; cases hba
  | placeCup p a n =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i c hc
        simp only [hc] at hs
        by_cases ha : a < i
        · simp only [if_pos ha] at hs ⊢
          have hD : ∀ Δ, ((Record.partsAt Cat leg K r a).disc.map fun da =>
              da.insertCups (plusKinds Cat r.program) (discLetters Cat r.program c.1).length
                (cupBlocks Cat r.program p (Record.gapPlan Cat K r))) = some Δ →
                Disc.PortsIn (Record.NodePort Cat leg K r) Δ := by
            intro Δ e
            simp only [Option.map_eq_some_iff] at e
            obtain ⟨da, hda, rfl⟩ := e
            exact Disc.portsIn_insertCups _ _ h0 da _ _ ((IH a ha).1 da hda)
          refine ⟨hD, fun b e => ?_⟩
          simp only [Option.map_eq_some_iff] at e
          obtain ⟨da, hda, rfl⟩ := e
          exact Body.portsIn_disc.mpr ⟨hD _ (by rw [hda]; rfl), Body.portsIn_nil⟩
        · simp only [if_neg ha]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotate a k =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i da c hda hc
        simp only [hda, hc, discParts] at hs
        have hq := hs _ rfl
        by_cases ha : a < i
        · rw [if_pos ha] at hda
          exact portsIn_of_disc rfl rfl (Disc.portsIn_pairing.mpr (portsIn_wrapItems Cat r.program h0 da c.1 ((IH a ha).1 da hda)))
        · rw [if_neg ha] at hda; cases hda
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | close a n p =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i da c hda hc
        simp only [hda, hc, discParts] at hs
        by_cases ha : a < i
        · rw [if_pos ha] at hda
          exact portsIn_of_disc rfl rfl (Disc.portsIn_pairing.mpr ((IH a ha).1 da hda))
        · rw [if_neg ha] at hda; cases hda
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | bend a k =>
      simp only [nodeParts] at hs ⊢
      split
      · rename_i da c hda hc
        simp only [hda, hc, discParts] at hs
        have hq := hs _ rfl
        by_cases ha : a < i
        · rw [if_pos ha] at hda
          exact portsIn_of_disc rfl rfl (Disc.portsIn_local.mpr ⟨hq, Body.portsIn_leg.mpr
            (Body.portsIn_disc.mpr ⟨(IH a ha).1 da hda, Body.portsIn_nil⟩)⟩)
        · rw [if_neg ha] at hda; cases hda
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | apply mm a =>
      simp only [nodeParts] at hs ⊢
      exact portsIn_compParts Cat r.program hs (envBody mm)
  | mcomp a mm =>
      simp only [nodeParts] at hs ⊢
      exact portsIn_regroupParts Cat r.program hs (envDisc a) (envBody mm)
  | transport _ _ _ => simp only [nodeParts]; exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | detached t w =>
      simp only [nodeParts] at hs ⊢
      split
      · next m hm =>
        split
        · next Δ hΔ =>
          simp only [hm, hΔ, discParts] at hs
          have hp : Δ.port = Cat.wl m := by
            have h' := hΔ
            simp only [detachedDisc, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
            obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h'
            rfl
          exact portsIn_of_disc rfl rfl (portsIn_detached Cat r.program leg i hΔ (Or.inr (Or.inl (Or.inl ⟨_, rfl⟩)))
            (hp ▸ hs _ rfl))
        · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  | rotMap tR tL j k =>
      simp only [nodeParts] at hs ⊢
      split
      · next Δ hΔ =>
        simp only [hΔ, discParts] at hs
        exact portsIn_of_disc rfl rfl (rotMap_portsIn Cat r.program leg K hΔ (hs _ rfl)
          (fun p hp => Or.inr (Or.inl (Or.inr hp))) (envDisc j))
      · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩


theorem Record.lt_of_partsAt_disc {j : ℕ} {Δ : Disc Letter (Piece P)}
    (h : (Record.partsAt Cat leg K r j).disc = some Δ) : j < r.exprs.length := by
  by_contra hj
  unfold Record.partsAt at h
  have := partsFrom_eq Cat r.program leg K (r.exprLegs K) (Record.gapPlan Cat K r) [] r.exprs
  simp only [List.length_nil] at this
  rw [this, List.getD_eq_default _ _ (by rw [length_foldApp]; omega)] at h
  cases h

variable {Cat leg K r}

/-- **The ports of the family, by items** (Lemma 14.43, 'A port is bounded'): every disc of the family of the disc
of a node has the empty port, the port of the disc of a subtree of a detached tree or a bounded port, or the string
of the letters of the source items of a node that has a disc. -/
theorem Record.familyPorts_items {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) {i : ℕ} (hi : i < r.exprs.length)
    {Δ : Disc Letter (Piece P)} (hΔ : (Record.partsAt Cat leg K r i).disc = some Δ) :
    ∀ e ∈ Δ.family, e.1.port = [] ∨ ((∃ s, e.1.port = detPort Cat s) ∨ PortWires Cat K e.1.port) ∨
      ∃ j S T, r.exprLegs K j = some (S, T) ∧
      (Record.partsAt Cat leg K r j).disc.isSome ∧ e.1.port = discLetters Cat r.program S := by
  intro e he
  rcases (Record.familyPorts Cat leg K r i hi).1 Δ hΔ e he with h | h | ⟨j, Δj, hj, hp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    have hjl := Record.lt_of_partsAt_disc Cat leg K r hj
    obtain ⟨S, T, hL, -, -, -⟩ := H.typed j hjl
    obtain ⟨-, hport, -, -⟩ := (parts_ok H hnc j hjl S T hL).1 Δj hj
    exact ⟨j, S, T, hL, by rw [hj]; rfl, hp.trans hport⟩

section Bounds

variable (Cat) (K) (leg) (r)

/-- **The sources of the nodes with discs are bounded ports.** -/
def Record.SourcesBounded : Prop :=
  ∀ j S T, r.exprLegs K j = some (S, T) → (Record.partsAt Cat leg K r j).disc.isSome →
    PortWires Cat K (discLetters Cat r.program S)

variable {Cat K leg r}

/-- **A port is bounded** (Section 14.10, after Lemma 14.43): when the sources of the nodes with discs are bounded
ports, every disc of the family of the disc of a node has at most four colour wires and four displacement wires in
its port. -/
theorem Record.familyPorts_bounded {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
    (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r) (hB : Record.SourcesBounded Cat leg K r)
    {i : ℕ} (hi : i < r.exprs.length) {Δ : Disc Letter (Piece P)}
    (hΔ : (Record.partsAt Cat leg K r i).disc = some Δ) : ∀ e ∈ Δ.family, PortWires Cat K e.1.port := by
  intro e he
  rcases Record.familyPorts_items H hnc hi hΔ e he with h | (⟨s, hs⟩ | hw) | ⟨j, S, T, hL, hd, hp⟩
  · rw [h]; exact portWires_nil Cat K
  · rw [hs]
    refine ⟨[[Cat.colourLetter s true], [Cat.colourLetter s false], [Cat.colourLetter s false]], rfl, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact Or.inl ⟨s, true, rfl⟩
      · exact Or.inl ⟨s, false, rfl⟩
      · exact Or.inl ⟨s, false, rfl⟩
    · have : ∀ c, ColourPart Cat [Cat.colourLetter s c] := fun c => ⟨s, c, rfl⟩
      simp [this]
    · have : ∀ c, ColourPart Cat [Cat.colourLetter s c] := fun c => ⟨s, c, rfl⟩
      simp [this]
  · exact hw
  · rw [hp]; exact hB j S T hL hd

end Bounds

end SymPlGH.Paper.Section14Composite
