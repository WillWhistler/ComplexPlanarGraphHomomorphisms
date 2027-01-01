module

public import SymPlGH.Paper.Section14PlusRotTextLeaves
public import SymPlGH.Paper.Section14PlusRotDenShapes
public import SymPlGH.Paper.Section14PlusRotOuterSim

/-!
# The keys of the sides of a rotated form count their variables (Lemma 14.36, with Lemma 14.43)

* In the expansion, a side of the map of a rotated form (`PlusCatalogue.sideE`) is its given expression, with its
  keys, or the transport of a current past the ports, with a reader and a key after each port, or the identity of the
  ports; so its keys (`sideKeys`) count its variables where those of the given expression do (`sideKeys_count`).
* In the regrouped disc, a side that is a map `β` is the chain of the blocks of its ports (`rotChainE`): the inclusion
  of the side (a reader at its source and its local tensor), at each seam the adjoint (its local tensor) and the
  inclusion (the reader and its local tensor), and the adjoint of the side (its local tensor), at the legs of the
  discs; so its keys (`rotChainKeys`) count its variables (`rotChainKeys_count`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P)

/-! ## The sides in the expansion -/

theorem sideKeys_count (ws : WordProgram) (i : ℕ) (s : Bool) (D : List (ℕ × Bool)) (ok : Bool)
    (wires tgtWires : List Item) (x : CExpr P.R.signature) (xk : List PlusVarKey) (hx : xk.length = plusVarCount x) :
    (sideKeys Cat ws i s D ok wires tgtWires xk).length = plusVarCount (Cat.sideE ws D ok wires tgtWires x) := by
  rw [plusVarCount_eq_length]
  rcases side_leaves_cases Cat ws i s D ok wires tgtWires x xk with ⟨h1, h2⟩ | ⟨D', M, -, h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, hx, plusVarCount_eq_length]
  · rw [h1, h2, length_transReads, length_transFKeys]
  · simp [h1, h2]

/-! ## The chains in the regrouped disc -/

section Chain

variable (ws : WordProgram)

theorem count_rotBlockE (s : Bool) (incl adj : Section14Composite.Piece P) (q : ℕ × Bool) :
    plusVarCount (rotBlockE Cat ws s incl adj q) = plusVarCount incl.expr + plusVarCount adj.expr := by
  simp only [rotBlockE, plusVarCount, plusVarCount_idPorts, plusVarCount_crossRight]
  have h := plusVarCount_eq_length (crossDualExpr Cat ws s [q])
  rw [leaves_crossDualExpr] at h
  simp only [List.length_nil] at h
  rw [h]
  omega

/-- **The variables of a chain**: those of its first inclusion, three at each seam, and those of its last adjoint. -/
theorem count_rotChainE (s : Bool) :
    ∀ (incl adj : Section14Composite.Piece P) (ss : List (Option (RotSide P))) (D : List (ℕ × Bool)),
      ss.length + 1 = D.length →
      (∀ x ∈ ss, ∃ sm, x = some sm ∧ plusVarCount sm.adj.expr + plusVarCount sm.incl.expr = 3) →
      plusVarCount (rotChainE Cat ws s incl ss adj D) = plusVarCount incl.expr + 3 * ss.length + plusVarCount adj.expr
  | incl, adj, ss, [], h, _ => by simp at h
  | incl, adj, ss, [q], h, _ => by
      have : ss = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this
      simp only [rotChainE, count_rotBlockE, List.length_nil]
      omega
  | incl, adj, [], q :: q' :: rest, h, _ => by simp at h
  | incl, adj, x :: ss, q :: q' :: rest, h, hs => by
      obtain ⟨sm, rfl, h3⟩ := hs x (by simp)
      have ih := count_rotChainE s sm.incl adj ss (q' :: rest) (by simpa using h)
        (fun y hy => hs y (by simp [hy]))
      simp only [rotChainE, plusVarCount, count_rotBlockE, plusVarCount_idPorts, ih, List.length_cons]
      omega

end Chain

section Keys

variable {K : RecordKit} {r : Record}

theorem length_seamKeysList (i : ℕ) (isR : Bool) (jA jI : Bool → ℕ → ℕ) (n : ℕ) :
    (((List.range n).filter (· ≠ 0)).flatMap (fun m => seamKeys i isR m (jA isR m) (jI isR m))).length =
      3 * (n - 1) := by
  have hr : (List.range n).filter (· ≠ 0) = (List.range (n - 1)).map (· + 1) := by
    cases n with
    | zero => rfl
    | succ n =>
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [List.filter_eq_self.mpr (fun a ha => by simp at ha ⊢; omega)]
  have hsum : ∀ l : List ℕ, (l.map (fun m => (seamKeys i isR m (jA isR m) (jI isR m)).length)).sum = 3 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [seamKeys, List.length_cons, List.length_nil]
        ring
  rw [hr, List.length_flatMap, hsum]
  simp

/-- **A seam of a side that is a map `β` has three variables**: the local tensor of the adjoint, the reader at the
source of the inclusion and its local tensor, at the legs of the discs. -/
theorem seamSide_count (cands : Bool → List Letter) {i tR tL j k ji ja : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2) (hja : 2 ≤ ja) (m : ℕ) (D : List (ℕ × Bool))
    {sp : RotSide P} {x : Option (RotSide P)}
    (h : seamSide Cat r.program (Record.discLeg Cat K r) cands i ji ja m D (some sp) = some x) :
    ∃ sm, x = some sm ∧ plusVarCount sm.adj.expr + plusVarCount sm.incl.expr = 3 := by
  simp only [seamSide, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  unfold seamAt at hp
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  obtain ⟨c, hc, a, ha, e, he, rfl⟩ := hp
  obtain ⟨kA, -, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨kI, -, rfl⟩ := Option.map_eq_some_iff.mp he
  have hcw := (seamWire_spec Cat hc).1.1
  refine ⟨_, rfl, ?_⟩
  simp only []
  rw [plusVarCount_eq_length, plusVarCount_eq_length, hcw, leaves_wrapOcc_adj hi hja, leaves_wrapOcc_incl hi hji]
  rfl

/-- **The keys of the chain of a side count its variables**, at the legs of the discs, the seams from `seamsOf`. -/
theorem rotChainKeys_count (cands : Bool → List Letter) {i tR tL j k : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (isR : Bool) {c₁ : List Item} {Yf uS uT : Word}
    {o oO : Option (RotSide P)}
    (hs : SideSpec Cat r.program (Record.discLeg Cat K r) K i (if isR then 0 else 1) (if isR then 3 else 2) Yf uS uT o)
    {ss' : List (Option (RotSide P) × Option (RotSide P))}
    (hss : seamsOf Cat r.program (Record.discLeg Cat K r) cands i (if isR then o else oO) (if isR then oO else o)
      (rotPorts Cat r.program c₁) 1 ((rotPorts Cat r.program c₁).length - 1) = some ss')
    (jA jI : Bool → ℕ → ℕ) :
    (rotChainKeys (Record.discLeg Cat K r) i isR (Cat.ports r.program c₁).length (rotPorts Cat r.program c₁).length
        jA jI o).length =
      plusVarCount (rotSideRegrouped Cat r.program c₁ o (ss'.map (if isR then Prod.fst else Prod.snd))) := by
  cases o with
  | none =>
      simp only [rotChainKeys, rotSideRegrouped, List.length_nil, plusVarCount_idPorts]
  | some sp =>
      have hpos : 0 < (rotPorts Cat r.program c₁).length := by
        unfold rotPorts
        cases h : dualPorts (Cat.ports r.program c₁) <;> simp
      obtain ⟨hlen, hsp⟩ := seamsOf_specS 1 _ hss
      have hji : (if isR then 0 else 1) < 2 := by cases isR <;> decide
      have hja : 2 ≤ (if isR then 3 else 2) := by cases isR <;> decide
      obtain ⟨kI, kA⟩ := side_keyedL Cat hi hji hja hs isR (Cat.ports r.program c₁).length
      have hseam : ∀ x ∈ ss'.map (if isR then Prod.fst else Prod.snd), ∃ sm, x = some sm ∧
          plusVarCount sm.adj.expr + plusVarCount sm.incl.expr = 3 := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨t, ht, hyt⟩ := List.getElem_of_mem hy
        have hyt' : ss'[t]? = some y := by rw [List.getElem?_eq_getElem ht, hyt]
        obtain ⟨hR, hL⟩ := hsp t y hyt'
        have hside : seamSide Cat r.program (Record.discLeg Cat K r) cands i (if isR then 0 else 1)
            (if isR then 3 else 2) (1 + t) (rotPorts Cat r.program c₁) (some sp) =
              some ((if isR then Prod.fst else Prod.snd) y) := by
          cases isR
          · simpa using hL
          · simpa using hR
        exact seamSide_count Cat cands hi hji hja (1 + t) (rotPorts Cat r.program c₁) hside
      simp only [rotChainKeys, rotSideRegrouped, List.length_append]
      rw [count_rotChainE Cat r.program sp.side sp.incl sp.adj _ _ (by simp [hlen]; omega) hseam,
        length_seamKeysList, kI.1.symm, kA.1.symm]
      simp only [sideLeaves, ↓reduceIte, Bool.false_eq_true, List.length_map, hlen, plusVarCount_eq_length]

end Keys

/-! ## The conditions of the sides -/

section Sides

variable {K : RecordKit} {r : Record} {d : ℕ} (Dt : PTData P.R.signature d) (A : Set (PlusVarKey → Option (Fin d)))

/-- **The conditions of a side of the map of a rotated form** (`RotSideOK`), from the counts of the given expression,
the shape of the items of the side (one wire in its source and its target for a map `β`, none for an identity) and the
agreement of the transport with its bent legs and the chain of the side (`hchain`). -/
theorem rotSideOK_of (cands : Bool → List Letter) {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (jA jI : Bool → ℕ → ℕ) (isR : Bool) {c₁ cS cT : List Item} {o oO : Option (RotSide P)}
    (hs : SideSpec Cat r.program (Record.discLeg Cat K r) K i (if isR then 0 else 1) (if isR then 3 else 2)
      (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program c₁))) (itemsWord r.program cS)
      (itemsWord r.program cT) o)
    {ss' : List (Option (RotSide P) × Option (RotSide P))}
    (hss : seamsOf Cat r.program (Record.discLeg Cat K r) cands i (if isR then o else oO) (if isR then oO else o)
      (rotPorts Cat r.program c₁) 1 ((rotPorts Cat r.program c₁).length - 1) = some ss')
    {x : CExpr P.R.signature} {xk : List PlusVarKey} (hxk : xk.length = plusVarCount x)
    (hwire : ∀ sp, o = some sp → ∃ a b, cS = [.wire a] ∧ cT = [.wire b])
    (hnone : o = none → cS = [] ∧ cT = [])
    (hchain : ∀ sp N M, o = some sp → sp.incl.src = [(N, true)] → sp.adj.tgt = [(M, true)] → ∀ ρ, ∀ α ∈ A,
      Dt.denC P.X (Cat.plusProgram r.program) ρ
          (bendE Cat r.program (dualPorts (Cat.ports r.program c₁)) N M
            (Cat.transF r.program (dualPorts (Cat.ports r.program c₁)) M)) α
          (transFKeys i isR 0 (dualPorts (Cat.ports r.program c₁)).length) =
        Dt.denC P.X (Cat.plusProgram r.program) ρ
          (rotChainE Cat r.program sp.side sp.incl (ss'.map (if isR then Prod.fst else Prod.snd)) sp.adj
            (rotPorts Cat r.program c₁)) α
          (rotChainKeys (Record.discLeg Cat K r) i isR (Cat.ports r.program c₁).length (rotPorts Cat r.program c₁).length
            jA jI (some sp))) :
    RotSideOK Cat r.program Dt A (Record.discLeg Cat K r) jA jI i isR c₁ cS cT o
      (ss'.map (if isR then Prod.fst else Prod.snd)) x xk :=
  ⟨sideKeys_count Cat r.program i isR _ true cS cT x xk hxk, rotChainKeys_count Cat cands hi isR hs hss jA jI, hwire,
    hchain, fun h hne => absurd (hnone h) hne⟩

end Sides

end SymPlGH.Paper.Section14Record
