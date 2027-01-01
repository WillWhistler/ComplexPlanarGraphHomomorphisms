module

public import SymPlGH.Paper.Section14PlusRotLeaves
public import SymPlGH.Paper.Section14PlusTextDiscPrime
public import SymPlGH.Paper.Section14PlusDiscLeavesParts

/-!
# The variables of the disc of a rotated form with the seams and the currents they read (Lemma 14.36, with Lemma 14.43)

The disc of the map of a rotated form with the seams (`rotMapDisc'`) has, between the wraps by its ports, at each seam
`m = 1, …, n - 1` of each side that is a map `β` (the left side first), the adjoint of the inclusion of a wire `c`
spelled `(M_m, true)` and the inclusion of `c`, at the counters of the adjoint and of the inclusion of the side
(`seamCtrA`, `seamCtrI`: `3`, `0` for the right side, `2`, `1` for the left side). At the legs of the discs
(`Record.discLeg`) the inclusion has a reader at its source, reading `(M_m, true)`, and the adjoint none; so the variable
leaves of a seam are an occurrence, the reader and an occurrence, keyed by `seamKeys` with those counters.

The variables of the term of the disc are keyed by `rotDiscKeysS` with these counters (`rotDiscKeysS_ok'`,
`RotDiscLeavesOK'`). More precisely (`rotDiscKeysS_dleaf`), the variable with the key `.trans i s m` reads the dual
current `(N, true)` of the wire of the source of the side at `m = 0` (the reader at the source of the inclusion of the
side) and the current `(M_m, true)` at a seam `m ≥ 1`, with `M_m` the current `M` of the wire of the target of the side
transported past the ports from the `m`-th on (`TransLeafD`); no variable has the key of the reader of a transport.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The counter of the adjoint at a seam**: that of the adjoint of the inclusion of the side, `3` for the right side
and `2` for the left side. -/
def seamCtrA : Bool → ℕ → ℕ := fun s _ => if s then 3 else 2

/-- **The counter of the inclusion at a seam**: that of the inclusion of the side, `0` for the right side and `1` for
the left side. -/
def seamCtrI : Bool → ℕ → ℕ := fun s _ => if s then 0 else 1

/-- **The data of the map of a rotated form** `.rotMap tR tL j k` at the node `i` of a record: the items of the two
sides, of the map and their splittings at `k`, the first items of the target of the map being nodes. -/
def RotNodeAt (i tR tL j k : ℕ) (cJ cR cL cLt cRt : List Item × List Item) : Prop :=
  r.exprs.getD i (.cup 0) = .rotMap tR tL j k ∧ ∃ lR lL lJ, r.exprLegs K tR = some lR ∧ r.exprLegs K tL = some lL ∧
    r.exprLegs K j = some lJ ∧ splitItems r.program k lJ.2 = some cJ ∧
    splitItems r.program ((itemsWord r.program lR.1).length - k) lR.1 = some cR ∧
    splitItems r.program ((itemsWord r.program lL.1).length - k) lL.1 = some cL ∧
    splitItems r.program k lL.2 = some cLt ∧ splitItems r.program k lR.2 = some cRt ∧
    cJ.1.all (itemIsNode r.program) = true

/-- **The current read after the port `m` of the side `s` in the disc with the seams**: at the map of a rotated form at
the node `i` whose side `s` is a map `β` from a wire `a` spelled `(N, true)` to a wire `b` spelled `(M, true)`, the
reader `x` reads `(N, true)` at `m = 0` (where the string has a port) and `(M_m, true)` at `m ≥ 1`, `M_m` the current
`M` transported past the ports of the rotation from the `m`-th on. -/
def TransLeafD (i : ℕ) (s : Bool) (m : ℕ) (x : CExpr P.R.signature) : Prop :=
  ∃ tR tL j k cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt ∧
    ∃ (a b : Letter) (N : ℕ), itemsWord r.program (if s then cR.1 else cL.1) = [a] ∧
      itemsWord r.program (if s then cRt.2 else cLt.2) = [b] ∧ Cat.wl a = [(N, true)] ∧
      Cat.wl b = [(Cat.trW (WordNode.dualWord (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))) N,
        true)] ∧
      ((m = 0 ∧ 0 < (Cat.ports r.program cJ.1).length ∧ x = .read (P.X.letterOf (N, true))) ∨
        (1 ≤ m ∧ x = .read (P.X.letterOf (Cat.trF r.program ((rotPorts Cat r.program cJ.1).drop m)
          (Cat.trW (WordNode.dualWord (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))) N), true))))

/-- The condition on a variable of the disc from its key: the current of `TransLeafD` at the key of a reader after a
port of a side, and no reader of a transport. -/
def TransKeyD : PlusVarKey → CExpr P.R.signature → Prop
  | .trans i s m, x => TransLeafD Cat K r i s m x
  | .transport _, _ => False
  | _, _ => True

/-- **A variable of the disc keyed by its key, with the current it reads**: keyed (`KeyLeaf`, at the legs of the discs)
and with the condition `TransKeyD`. -/
def DLeaf (key : PlusVarKey) (x : CExpr P.R.signature) : Prop :=
  KeyLeaf Cat K r (Record.discLeg Cat K r) key x ∧ TransKeyD Cat K r key x

theorem dleaf_rot (i j : ℕ) (o : Option (ℕ × ℕ)) (x : CExpr P.R.signature)
    (h : KeyLeaf Cat K r (Record.discLeg Cat K r) (.rot i j o) x) : DLeaf Cat K r (.rot i j o) x :=
  ⟨h, trivial⟩

/-! ## The local tensors of the sides and of the seams at the legs of the discs -/

section Pieces

variable {Cat K r}

theorem leaves_wrapOcc_incl {i tR tL j k ji : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    (kx : Fin P.R.signature.coupons) (b₀ : Letter) (v : Word) :
    plusVarLeaves (Cat.wrapOcc r.program (Record.discLeg Cat K r i ji) kx [b₀] v) =
      [.read (P.X.letterOf b₀), .occ kx] := by
  have hl := discLeg_rotMap Cat K r hi
  have e1 := leaves_readsAt_nil Cat r (Record.discLeg Cat K r i ji) 1 v (fun o c ho => by
    rw [hl, ite_eq_right (by omega)]; rfl)
  have h0 : Record.discLeg Cat K r i ji 0 b₀ = .read (P.X.letterOf b₀) := by rw [hl, ite_eq_left ⟨hji, rfl⟩]
  simp only [PlusCatalogue.wrapOcc, plusVarLeaves, List.length_cons, List.length_nil, Nat.zero_add, e1]
  simp only [PlusCatalogue.readsAt, plusVarLeaves, h0]
  rfl

theorem leaves_wrapOcc_adj {i tR tL j k ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hja : 2 ≤ ja)
    (ky : Fin P.R.signature.coupons) (u v : Word) :
    plusVarLeaves (Cat.wrapOcc r.program (Record.discLeg Cat K r i ja) ky u v) = [.occ ky] := by
  have hl := discLeg_rotMap Cat K r hi
  have z := fun off w => leaves_readsAt_nil Cat r (Record.discLeg Cat K r i ja) off w (fun o c _ => by
    rw [hl, ite_eq_right (by omega)]; rfl)
  simp only [PlusCatalogue.wrapOcc, plusVarLeaves, z, List.nil_append, List.append_nil]

theorem rotOccKeys_incl {i tR tL j k ji : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    (b₀ : Letter) (v : Word) :
    rotOccKeys (Record.discLeg Cat K r) i ji [b₀] v = [.rot i ji (some (0, 0)), .rot i ji none] := by
  have hl := discLeg_rotMap Cat K r hi
  have e1 := rotLegKeysAt_nil (Record.discLeg Cat K r) i ji 1 v (fun o c ho => by
    rw [hl, ite_eq_right (by omega)]; rfl)
  have h0 : Record.discLeg Cat K r i ji 0 b₀ = .read (P.X.letterOf b₀) := by rw [hl, ite_eq_left ⟨hji, rfl⟩]
  simp only [rotOccKeys, List.length_cons, List.length_nil, Nat.zero_add, e1, rotLegKeysAt, h0]
  rfl

theorem rotOccKeys_adj {i tR tL j k ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hja : 2 ≤ ja)
    (u v : Word) : rotOccKeys (Record.discLeg Cat K r) i ja u v = [.rot i ja none] := by
  have hl := discLeg_rotMap Cat K r hi
  have z := fun off w => rotLegKeysAt_nil (Record.discLeg Cat K r) i ja off w (fun o c _ => by
    rw [hl, ite_eq_right (by omega)]; rfl)
  simp only [rotOccKeys, z, List.nil_append, List.append_nil]

theorem keyLeaf_rot_read {i tR tL j k ji : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    {b₀ : Letter} {a' : Letter} (hb : b₀ ∈ Cat.wl a') :
    KeyLeaf Cat K r (Record.discLeg Cat K r) (.rot i ji (some (0, 0))) (.read (P.X.letterOf b₀)) := by
  refine ⟨b₀, ?_, a', hb⟩
  rw [discLeg_rotMap Cat K r hi, ite_eq_left ⟨hji, rfl⟩]
  simp [plusVarLeaves]

end Pieces

/-! ## The variable leaves of the disc with the seams -/

section Leaves

variable (ws : WordProgram)

/-- The variable leaves of the seams in their order: at each seam the left side (the adjoint, then the inclusion),
then the right side. -/
def seamsLeavesS (ss : List (Option (RotSide P) × Option (RotSide P))) : List (CExpr P.R.signature) :=
  ss.flatMap fun x => sideLeaves false x.2 ++ sideLeaves true x.2 ++ sideLeaves false x.1 ++ sideLeaves true x.1

theorem leaves_seamAdjR (oL sR : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((seamAdjR Cat oL sR Δ).term (plusKinds Cat ws))) =
      sideLeaves false sR ++ plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  cases sR with
  | none => rfl
  | some sp =>
      simp only [seamAdjR, Disc.term, Body.term, flatten, plusVarLeaves, leaves_idPorts, sideLeaves,
        Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem leaves_seamInclR (oL sR : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((seamInclR Cat oL sR Δ).term (plusKinds Cat ws))) =
      sideLeaves true sR ++ plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  cases sR with
  | none => rfl
  | some sp =>
      simp only [seamInclR, Disc.term, Body.term, flatten, plusVarLeaves, leaves_idPorts, sideLeaves, ↓reduceIte,
        List.append_nil]

theorem leaves_seamDiscS (oR oL : Option (RotSide P)) (x : Option (RotSide P) × Option (RotSide P))
    (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((seamDisc Cat oR oL x Δ).term (plusKinds Cat ws))) =
      sideLeaves false x.2 ++ sideLeaves true x.2 ++ sideLeaves false x.1 ++ sideLeaves true x.1 ++
        plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  simp only [seamDisc, leaves_adjL, leaves_inclL, leaves_seamAdjR, leaves_seamInclR, List.append_assoc]

theorem leaves_rotWrapS (oR oL : Option (RotSide P)) (q : ℕ × Bool) (Δ : Disc Letter (Section14Composite.Piece P)) :
    plusVarLeaves (flatten Cat ws ((rotWrap Cat ws oR oL q Δ).term (plusKinds Cat ws))) =
      plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  simp only [rotWrap, Disc.term, flatten, plusVarLeaves, leaves_idPorts, leaves_rotChi, plusKinds, leaves_cupPorts,
    List.nil_append, List.append_nil]

/-- **The variable leaves of the wraps with the seams**: those of the seams in their order, then those of the disc
inside. -/
theorem leaves_rotWrapsS (oR oL : Option (RotSide P)) (Δ : Disc Letter (Section14Composite.Piece P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (D : List (ℕ × Bool)), ss.length + 1 = D.length →
      plusVarLeaves (flatten Cat ws ((rotWraps' Cat ws oR oL ss D Δ).term (plusKinds Cat ws))) =
        seamsLeavesS ss ++ plusVarLeaves (flatten Cat ws (Δ.term (plusKinds Cat ws)))
  | _, [], h => by simp at h
  | ss, [q], h => by
      have : ss = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this
      simp only [rotWraps', leaves_rotWrapS, seamsLeavesS, List.flatMap_nil, List.nil_append]
  | ss, q :: q' :: rest, h => by
      cases ss with
      | nil => simp at h
      | cons s0 ss' =>
          have h' : ss'.length + 1 = (q' :: rest).length := by simpa using h
          simp only [rotWraps', List.headD_cons, List.tail_cons, leaves_rotWrapS, leaves_seamDiscS,
            leaves_rotWrapsS oR oL Δ ss' (q' :: rest) h', seamsLeavesS, List.flatMap_cons, List.append_assoc]

/-- **The variable leaves of the disc of a rotated form with the seams**: the inclusions of the right and of the left
side, the seams, the adjoints of the inclusions of the left and of the right side, the disc of the map. -/
theorem leaves_rotDiscS (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (dJ : Disc Letter (Section14Composite.Piece P))
    (hss : ss.length + 1 = (rotPorts Cat ws c₁).length) :
    plusVarLeaves (flatten Cat ws ((rotDisc' Cat ws oR oL ss c₁ c₂ dJ).term (plusKinds Cat ws))) =
      sideLeaves true oR ++ sideLeaves true oL ++ seamsLeavesS ss ++ sideLeaves false oL ++ sideLeaves false oR ++
        plusVarLeaves (flatten Cat ws (dJ.term (plusKinds Cat ws))) := by
  have hp : plusVarLeaves (flatten Cat ws ((rotDisc' Cat ws oR oL ss c₁ c₂ dJ).term (plusKinds Cat ws))) =
      plusVarLeaves (flatten Cat ws ((inclR oR oL (inclL Cat oR oL (rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁)
        (adjL Cat oR oL (adjR Cat oR oL dJ))))).term (plusKinds Cat ws))) := by
    simp only [rotDisc', Disc.term, flatten, plusVarLeaves, leaves_idPorts, leaves_capPorts, List.append_nil]
  rw [hp, leaves_inclR, leaves_inclL, leaves_rotWrapsS Cat ws oR oL _ ss _ hss, leaves_adjL, leaves_adjR]
  simp only [List.append_assoc]

end Leaves

/-! ## The keys and the currents -/

section Keys

variable {Cat K r}

/-- **A side keyed with its currents**: the inclusion of a side that is a map `β` from `a` spelled `(N, true)` has the
reader of `(N, true)` at its source, with the key `.trans i s 0` where the string has a port, and its local tensor;
the adjoint its local tensor. -/
theorem side_dleaf {i tR tL j k ji ja : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2)
    (hja : 2 ≤ ja) {Yf uS uT : Word} {o : Option (RotSide P)}
    (h : SideSpec Cat r.program (Record.discLeg Cat K r) K i ji ja Yf uS uT o) (s : Bool) (nports : ℕ)
    (htr : ∀ (a b : Letter) (N : ℕ), uS = [a] → uT = [b] → Cat.wl a = [(N, true)] →
      Cat.wl b = [(Cat.trW (WordNode.dualWord Yf) N, true)] → 0 < nports →
        TransLeafD Cat K r i s 0 (.read (P.X.letterOf (N, true)))) :
    List.Forall₂ (DLeaf Cat K r) (rotSideInclKeys (Record.discLeg Cat K r) i ji s nports o) (sideLeaves true o) ∧
      List.Forall₂ (DLeaf Cat K r) (rotSideAdjKeys (Record.discLeg Cat K r) i ja o) (sideLeaves false o) := by
  cases o with
  | none => exact ⟨.nil, .nil⟩
  | some sp =>
    obtain ⟨a, b, N, x, y, hS, hT, -, -, ha, -, -, hb, hx, hy, rfl⟩ := h
    obtain ⟨kx, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨ky, -, rfl⟩ := Option.map_eq_some_iff.mp hy
    rw [ha]
    constructor
    · simp only [sideLeaves, ↓reduceIte, rotSideInclKeys]
      rw [leaves_wrapOcc_incl hi hji, rotOccKeys_incl hi hji]
      simp only [List.map_cons, List.map_nil]
      refine .cons ?_ (.cons ⟨⟨kx, rfl⟩, trivial⟩ .nil)
      by_cases hn : 0 < nports
      · simp only [rotInclKey, hn, hji, and_self, ↓reduceIte]
        exact ⟨⟨(N, true), rfl, a, by rw [ha]; simp⟩, htr a b N hS hT ha hb hn⟩
      · simp only [rotInclKey, hn, false_and, ↓reduceIte]
        exact dleaf_rot Cat K r _ _ _ _ (keyLeaf_rot_read hi hji (a' := a) (by rw [ha]; simp))
    · simp only [sideLeaves, Bool.false_eq_true, ↓reduceIte, rotSideAdjKeys]
      rw [leaves_wrapOcc_adj hi hja, rotOccKeys_adj hi hja]
      exact .cons ⟨⟨ky, rfl⟩, trivial⟩ .nil

/-- The seams of the two sides from the `m`-th on, with their specification. -/
theorem seamsOf_specS {cands : Bool → List Letter} {i : ℕ} {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)} :
    ∀ (m k : ℕ) {ss : List (Option (RotSide P) × Option (RotSide P))},
      seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL D m k = some ss →
        ss.length = k ∧ ∀ (t : ℕ) (x : Option (RotSide P) × Option (RotSide P)), ss[t]? = some x →
          seamSide Cat r.program (Record.discLeg Cat K r) cands i 0 3 (m + t) D oR = some x.1 ∧
            seamSide Cat r.program (Record.discLeg Cat K r) cands i 1 2 (m + t) D oL = some x.2
  | _, 0, ss, h => by
      simp only [seamsOf, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun t x hx => by simp at hx⟩
  | m, k + 1, ss, h => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨pR, hR, pL, hL, ss', hss', rfl⟩ := h
      obtain ⟨hlen, hsp⟩ := seamsOf_specS (m + 1) k hss'
      refine ⟨by simp [hlen], fun t x hx => ?_⟩
      rcases t with _ | t
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
        subst hx
        exact ⟨by simpa using hR, by simpa using hL⟩
      · simp only [List.getElem?_cons_succ] at hx
        have := hsp t x hx
        rw [show m + (t + 1) = m + 1 + t by omega]
        exact this

/-- **One seam of one side keyed with its current**: none for an identity side; for a map `β` the adjoint, the reader
of `(M_m, true)` with the key `.trans i s m`, and the inclusion. -/
theorem seamSide_dleaf {cands : Bool → List Letter} {i tR tL j k ji ja : ℕ}
    (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) (hji : ji < 2) (hja : 2 ≤ ja) (s : Bool) (m : ℕ)
    (D : List (ℕ × Bool)) {o : Option (RotSide P)} {x : Option (RotSide P)}
    (h : seamSide Cat r.program (Record.discLeg Cat K r) cands i ji ja m D o = some x)
    (htr : ∀ sp, o = some sp →
      TransLeafD Cat K r i s m (.read (P.X.letterOf (Cat.trF r.program (D.drop m) (sideCur sp), true)))) :
    List.Forall₂ (DLeaf Cat K r) (if o.isSome then [.rot i ja none, .trans i s m, .rot i ji none] else [])
      (sideLeaves false x ++ sideLeaves true x) := by
  cases o with
  | none =>
      simp only [seamSide, Option.some.injEq] at h
      subst h
      exact .nil
  | some sp =>
      simp only [seamSide, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, rfl⟩ := h
      unfold seamAt at hp
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
      obtain ⟨c, hc, a, ha, e, he, rfl⟩ := hp
      obtain ⟨kA, -, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨kI, -, rfl⟩ := Option.map_eq_some_iff.mp he
      have hcw := (seamWire_spec Cat hc).1.1
      simp only [sideLeaves, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
      rw [hcw, leaves_wrapOcc_adj hi hja, leaves_wrapOcc_incl hi hji]
      refine .cons ⟨⟨kA, rfl⟩, trivial⟩ (.cons ⟨⟨_, rfl, c, by rw [hcw]; simp⟩, htr sp rfl⟩
        (.cons ⟨⟨kI, rfl⟩, trivial⟩ .nil))

end Keys

/-! ## The map of a rotated form -/

section Map

variable {Cat K r}

/-- **The variable leaves of the seams keyed with their currents** by the keys of the seams in their order. -/
theorem seams_dleaf {cands : Bool → List Letter} {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    {oR oL : Option (RotSide P)} {D : List (ℕ × Bool)}
    (htrR : ∀ sp m, oR = some sp → 1 ≤ m →
      TransLeafD Cat K r i true m (.read (P.X.letterOf (Cat.trF r.program (D.drop m) (sideCur sp), true))))
    (htrL : ∀ sp m, oL = some sp → 1 ≤ m →
      TransLeafD Cat K r i false m (.read (P.X.letterOf (Cat.trF r.program (D.drop m) (sideCur sp), true)))) :
    ∀ (m n : ℕ) {ss : List (Option (RotSide P) × Option (RotSide P))},
      1 ≤ m → seamsOf Cat r.program (Record.discLeg Cat K r) cands i oR oL D m n = some ss →
        List.Forall₂ (DLeaf Cat K r)
          (((List.range n).map (· + m)).flatMap fun m' =>
            (if oL.isSome then seamKeys i false m' (seamCtrA false m') (seamCtrI false m') else []) ++
              (if oR.isSome then seamKeys i true m' (seamCtrA true m') (seamCtrI true m') else []))
          (seamsLeavesS ss)
  | _, 0, ss, _, h => by
      simp only [seamsOf, Option.some.injEq] at h
      subst h
      exact .nil
  | m, n + 1, ss, hm, h => by
      simp only [seamsOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨pR, hR, pL, hL, ss', hss', rfl⟩ := h
      have ih := seams_dleaf hi htrR htrL (m + 1) n (by omega) hss'
      have e : ((List.range (n + 1)).map (· + m)) = m :: ((List.range n).map (· + (m + 1))) := by
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.map_map]
        congr 1
        · omega
        · refine List.map_congr_left fun x _ => ?_
          simp only [Function.comp_apply]
          omega
      rw [e, List.flatMap_cons]
      simp only [seamsLeavesS, List.flatMap_cons] at ih ⊢
      have sL := seamSide_dleaf hi (by decide : (1 : ℕ) < 2) (by decide : 2 ≤ 2) false m D hL
        (fun sp h => htrL sp m h hm)
      have sR := seamSide_dleaf hi (by decide : (0 : ℕ) < 2) (by decide : 2 ≤ 3) true m D hR
        (fun sp h => htrR sp m h hm)
      have eL : (if oL.isSome then seamKeys i false m (seamCtrA false m) (seamCtrI false m) else []) =
          (if oL.isSome then [.rot i 2 none, .trans i false m, .rot i 1 none] else []) := rfl
      have eR : (if oR.isSome then seamKeys i true m (seamCtrA true m) (seamCtrI true m) else []) =
          (if oR.isSome then [.rot i 3 none, .trans i true m, .rot i 0 none] else []) := rfl
      rw [eL, eR]
      have := List.rel_append (List.rel_append sL sR) ih
      simpa only [List.append_assoc] using this

theorem seamOrder_keysS (n : ℕ) (hasR hasL : Bool) (i : ℕ) (jA jI : Bool → ℕ → ℕ) :
    (seamOrder n hasR hasL).flatMap (fun sm => seamKeys i sm.1 sm.2 (jA sm.1 sm.2) (jI sm.1 sm.2)) =
      ((List.range (n - 1)).map (· + 1)).flatMap fun m' =>
        (if hasL then seamKeys i false m' (jA false m') (jI false m') else []) ++
          (if hasR then seamKeys i true m' (jA true m') (jI true m') else []) := by
  have hr : (List.range n).filter (· ≠ 0) = (List.range (n - 1)).map (· + 1) := by
    cases n with
    | zero => rfl
    | succ n =>
        rw [List.range_succ_eq_map, List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [List.filter_eq_self.mpr (fun a ha => by simp at ha ⊢; omega)]
  unfold seamOrder
  rw [hr, List.flatMap_assoc]
  refine List.flatMap_congr fun m' _ => ?_
  cases hasL <;> cases hasR <;> simp

/-- The side of a map `β` has the current `M` of the wire of its target. -/
theorem sideCur_of_spec {ws : WordProgram} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i ji ja : ℕ}
    {Yf uS uT : Word} {sp : RotSide P} (h : SideSpec Cat ws leg K i ji ja Yf uS uT (some sp)) :
    ∃ a b N, uS = [a] ∧ uT = [b] ∧ Cat.wl a = [(N, true)] ∧ Cat.wl b = [(Cat.trW (WordNode.dualWord Yf) N, true)] ∧
      sideCur sp = Cat.trW (WordNode.dualWord Yf) N := by
  obtain ⟨a, b, N, x, y, hS, hT, -, -, ha, -, -, hb, -, -, rfl⟩ := h
  refine ⟨a, b, N, hS, hT, ha, hb, ?_⟩
  simp [sideCur, hb]

/-- **The maps of rotated forms of the family with the seams are keyed by `rotDiscKeysS` with their currents**: the
condition `DLeaf` passes from the keys of the disc of the map of the form to those of the disc of the node. -/
def RotDiscDLeavesOK (cands : Bool → List Letter) : Prop :=
  ∀ (i tR tL j k : ℕ) (Δj Δ : Disc Letter (Section14Composite.Piece P)) (ksJ : List PlusVarKey),
    r.exprs.getD i (.cup 0) = .rotMap tR tL j k →
    List.Forall₂ (DLeaf Cat K r) ksJ (plusVarLeaves (flatten Cat r.program (Δj.term (plusKinds Cat r.program)))) →
      rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some Δj) i tR tL j k = some Δ →
        List.Forall₂ (DLeaf Cat K r)
          (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k ksJ)
          (plusVarLeaves (flatten Cat r.program (Δ.term (plusKinds Cat r.program))))

variable (Cat K r) in
/-- **The variables of the disc of the map of a rotated form with the seams are keyed by `rotDiscKeysS`**, for every
condition `R` on the variables that follows from `DLeaf` and holds at the disc of the map of the form. -/
theorem rotDiscKeysS_rel (cands : Bool → List Letter) (R : PlusVarKey → CExpr P.R.signature → Prop)
    (hR : ∀ key x, DLeaf Cat K r key x → R key x) (i tR tL j k : ℕ) (Δj Δ : Disc Letter (Section14Composite.Piece P))
    (ksJ : List PlusVarKey) (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k)
    (hJ : List.Forall₂ R ksJ (plusVarLeaves (flatten Cat r.program (Δj.term (plusKinds Cat r.program)))))
    (hΔ : rotMapDisc' Cat r.program (Record.discLeg Cat K r) cands K (r.exprLegs K) (some Δj) i tR tL j k = some Δ) :
    List.Forall₂ R
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI i tR tL j k ksJ)
      (plusVarLeaves (flatten Cat r.program (Δ.term (plusKinds Cat r.program)))) := by
  have hR' : ∀ {ks : List PlusVarKey} {xs : List (CExpr P.R.signature)}, List.Forall₂ (DLeaf Cat K r) ks xs →
      List.Forall₂ R ks xs := fun h => h.imp fun {a b} hab => hR a b hab
  unfold rotMapDisc' at hΔ
  unfold rotDiscKeysS
  split at hΔ
  · rename_i dJ' lR lL lJ e1 e2 e3 e4
    cases e1
    rw [e2, e3, e4]
    split at hΔ
    · rename_i cJ cR cL cLt cRt f1 f2 f3 f4 f5
      simp only [f1, f2, f3, f4, f5]
      split_ifs at hΔ with hn
      split at hΔ
      · rename_i oR oL g1 g2
        obtain ⟨ss, hss, rfl⟩ := Option.map_eq_some_iff.mp hΔ
        simp only [hn, ↓reduceIte, g1, g2]
        have hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt :=
          ⟨hi, lR, lL, lJ, e2, e3, e4, f1, f2, f3, f4, f5, hn⟩
        have hRs := rotSidePieces_spec Cat _ _ g1
        have hLs := rotSidePieces_spec Cat _ _ g2
        have sR := side_dleaf hi (by decide : (0 : ℕ) < 2) (by decide : 2 ≤ 3) hRs true
          (Cat.ports r.program cJ.1).length
          (fun a b N hS hT ha hb hp => ⟨tR, tL, j, k, cJ, cR, cL, cLt, cRt, hnode, a, b, N, hS, hT, ha, hb,
            Or.inl ⟨rfl, hp, rfl⟩⟩)
        have sL := side_dleaf hi (by decide : (1 : ℕ) < 2) (by decide : 2 ≤ 2) hLs false
          (Cat.ports r.program cJ.1).length
          (fun a b N hS hT ha hb hp => ⟨tR, tL, j, k, cJ, cR, cL, cLt, cRt, hnode, a, b, N, hS, hT, ha, hb,
            Or.inl ⟨rfl, hp, rfl⟩⟩)
        have hlen := (seamsOf_specS 1 _ hss).1
        have hpos : 0 < (rotPorts Cat r.program cJ.1).length := by
          unfold rotPorts
          cases h : dualPorts (Cat.ports r.program cJ.1) <;> simp
        have sS := seams_dleaf hi
          (fun sp m h hm => by
            subst h
            obtain ⟨a, b, N, hS, hT, ha, hb, hc⟩ := sideCur_of_spec hRs
            rw [hc]
            exact ⟨tR, tL, j, k, cJ, cR, cL, cLt, cRt, hnode, a, b, N, hS, hT, ha, hb, Or.inr ⟨hm, rfl⟩⟩)
          (fun sp m h hm => by
            subst h
            obtain ⟨a, b, N, hS, hT, ha, hb, hc⟩ := sideCur_of_spec hLs
            rw [hc]
            exact ⟨tR, tL, j, k, cJ, cR, cL, cLt, cRt, hnode, a, b, N, hS, hT, ha, hb, Or.inr ⟨hm, rfl⟩⟩)
          1 _ le_rfl hss
        rw [← seamOrder_keysS] at sS
        rw [leaves_rotDiscS Cat r.program oR oL ss cJ.1 cJ.2 Δj (by omega)]
        exact List.rel_append (List.rel_append (List.rel_append (List.rel_append (List.rel_append (hR' sR.1)
          (hR' sL.1)) (hR' sS)) (hR' sL.2)) (hR' sR.2)) hJ
      · cases hΔ
    · cases hΔ
  · cases hΔ

variable (Cat K r) in
/-- **The variables of the disc of the map of a rotated form with the seams are keyed by `rotDiscKeysS` with their
currents** (`TransLeafD`). -/
theorem rotDiscKeysS_dleaf (cands : Bool → List Letter) : RotDiscDLeavesOK (Cat := Cat) (K := K) (r := r) cands :=
  fun i tR tL j k Δj Δ ksJ hi hJ hΔ =>
    rotDiscKeysS_rel Cat K r cands (DLeaf Cat K r) (fun _ _ h => h) i tR tL j k Δj Δ ksJ hi hJ hΔ

variable (Cat K r) in
/-- **The variables of the disc of the map of a rotated form with the seams are keyed by `rotDiscKeysS`**, with the
counters of the seams `seamCtrA`, `seamCtrI` (`RotDiscLeavesOK'`, at the legs of the discs). -/
theorem rotDiscKeysS_ok' (cands : Bool → List Letter) :
    RotDiscLeavesOK' Cat K cands r
      (rotDiscKeysS Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) seamCtrA seamCtrI) := by
  intro i tR tL j k Δj Δ ksJ hi hJ hΔ
  exact (keyed_iff_forall₂ Cat K r _ _ _).mpr (rotDiscKeysS_rel Cat K r cands _ (fun _ _ h => h.1) i tR tL j k Δj Δ
    ksJ hi ((keyed_iff_forall₂ Cat K r _ _ _).mp hJ) hΔ)

end Map

end SymPlGH.Paper.Section14Record
