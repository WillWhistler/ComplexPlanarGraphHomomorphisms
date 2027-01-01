module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingTagSited
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoSiteMap

/-!
# The expansions of the ordinary nodes related with their tags (Section 14.10; proof of Lemma 14.23)

The expansion of an ordinary node of a record (neither a detached tree nor a fixed tensor) over two environments of
earlier nodes related with their tags (`OptTSited`) is related with its tags to itself over the second environment,
its tags assembled from the tagged template of the node (`optTSited_nodePlus`): the literal tokens of the template are
tagged by the node, which is not special, and the earlier nodes keep their tags.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} {spec : ℕ → Bool} {Site : CExpr S → CExpr S → Prop}

variable (spec Site) in
/-- **Two optional expressions with optional tags related with their tags**: both absent, or both present with their
tags and related with them. -/
def OptTSited (a : Option (CExpr S)) (A : Option (List CToken)) (b : Option (CExpr S)) (B : Option (List CToken)) :
    Prop :=
  (a = none ∧ b = none) ∨ ∃ x X x' X', a = some x ∧ A = some X ∧ b = some x' ∧ B = some X' ∧ TSited spec Site x X x' X'

/-- **A literal subterm with tags of one ordinary node is related to itself.** -/
theorem tsited_mapIdx {i : ℕ} (hi : spec i = false) (c : CExpr S) (g : ℕ → CToken → CToken)
    (hg : ∀ j x, (g j x).1 = i) : TSited spec Site c (c.tokens.mapIdx g) c (c.tokens.mapIdx g) := by
  refine .refl (by simp) fun τ hτ => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
  rw [List.getElem_mapIdx, hg]
  exact hi

end Generic


section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) {spec : ℕ → Bool}
  {Site : CExpr P.R.signature → CExpr P.R.signature → Prop}

theorem optTSited_juxt {i : ℕ} (env env' : ℕ → Option (CExpr P.R.signature)) (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a b : ℕ) :
    OptTSited spec Site ((env a).bind fun x => (env b).map fun y => .tensor x y)
      (assemble (tagTm i (some [.inr a, .inr b, .inl [tensTok]])) envT)
      ((env' a).bind fun x => (env' b).map fun y => .tensor x y)
      (assemble (tagTm i (some [.inr a, .inr b, .inl [tensTok]])) envT') := by
  rcases henv a with ⟨h1, h1'⟩ | ⟨x, X, x', X', h1, h2, h3, h4, hx⟩
  · left; simp [h1, h1']
  rcases henv b with ⟨g1, g1'⟩ | ⟨y, Y, y', Y', g1, g2, g3, g4, hy⟩
  · left; simp [h1, h3, g1, g1']
  right
  refine ⟨_, _, _, _, by simp [h1, g1], ?_, by simp [h3, g3], ?_, .tensor (tagTok i 2 0) (tagTok i 2 0) hx hy⟩
  · simp [tagTm, tagSegsFrom, assemble, h2, g2]
  · simp [tagTm, tagSegsFrom, assemble, h4, g4]

theorem optTSited_comp2 {i : ℕ} (env env' : ℕ → Option (CExpr P.R.signature)) (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a b : ℕ) :
    OptTSited spec Site ((env a).bind fun x => (env b).map fun y => .comp x y)
      (assemble (tagTm i (some [.inr a, .inr b, .inl [compTok]])) envT)
      ((env' a).bind fun x => (env' b).map fun y => .comp x y)
      (assemble (tagTm i (some [.inr a, .inr b, .inl [compTok]])) envT') := by
  rcases henv a with ⟨h1, h1'⟩ | ⟨x, X, x', X', h1, h2, h3, h4, hx⟩
  · left; simp [h1, h1']
  rcases henv b with ⟨g1, g1'⟩ | ⟨y, Y, y', Y', g1, g2, g3, g4, hy⟩
  · left; simp [h1, h3, g1, g1']
  right
  refine ⟨_, _, _, _, by simp [h1, g1], ?_, by simp [h3, g3], ?_, .comp (tagTok i 2 0) (tagTok i 2 0) hx hy⟩
  · simp [tagTm, tagSegsFrom, assemble, h2, g2]
  · simp [tagTm, tagSegsFrom, assemble, h4, g4]

/-- A literal expression of an ordinary node with its tagged template. -/
theorem optTSited_lit {i : ℕ} (hi : spec i = false) (o : Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken)) :
    OptTSited spec Site o (assemble (tagTm i (o.map fun x => [.inl x.tokens])) envT) o
      (assemble (tagTm i (o.map fun x => [.inl x.tokens])) envT') := by
  cases o with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some x =>
      refine Or.inr ⟨x, _, x, _, rfl, ?_, rfl, ?_, tsited_mapIdx hi x (fun j _ => tagTok i 0 j) (fun _ _ => rfl)⟩
      · simp [tagTm, tagSegsFrom, assemble]
      · simp [tagTm, tagSegsFrom, assemble]

/-- A composite of an earlier node and a literal expression, with its tagged template. -/
theorem optTSited_compLitR {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a : ℕ) (Rt : CExpr P.R.signature)
    (L : List CToken) (hL : L = Rt.tokens ++ [compTok]) :
    OptTSited spec Site ((env a).map fun x => .comp x Rt) (assemble (tagTm i (some [.inr a, .inl L])) envT)
      ((env' a).map fun x => .comp x Rt) (assemble (tagTm i (some [.inr a, .inl L])) envT') := by
  rcases henv a with ⟨h1, h1'⟩ | ⟨x, X, x', X', h1, h2, h3, h4, hx⟩
  · left; simp [h1, h1']
  right
  subst hL
  refine ⟨_, _, _, _, by simp [h1], ?_, by simp [h3], ?_,
    .comp (tagTok i 1 Rt.tokens.length) (tagTok i 1 Rt.tokens.length) hx
      (tsited_mapIdx hi Rt (fun j _ => tagTok i 1 j) (fun _ _ => rfl))⟩
  · simp [tagTm, tagSegsFrom, assemble, h2, List.mapIdx_append]
  · simp [tagTm, tagSegsFrom, assemble, h4, List.mapIdx_append]

theorem optTSited_placeCup {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (p a n : ℕ) :
    OptTSited spec Site (Cat.nodePlus ws leg K legs env i (.placeCup p a n))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.placeCup p a n))) envT)
      (Cat.nodePlus ws leg K legs env' i (.placeCup p a n))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.placeCup p a n))) envT') := by
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate]
  cases hl : legs a with
  | none => left; simp [hl]
  | some la =>
      cases hs : splitItems ws n la.2 with
      | none => left; simp [hs]
      | some c =>
          have := optTSited_compLitR hi env env' envT envT' henv a
            (.tensor (Cat.idPorts ws (Cat.ports ws c.1))
              (.tensor (.cup (Cat.flatAddr ws p, false)) (Cat.idPorts ws (Cat.ports ws c.2)))) _ rfl
          simpa [CExpr.tokens, tokens_idPorts, Option.map_eq_bind, hs] using this

theorem optTSited_close {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a n p : ℕ) :
    OptTSited spec Site (Cat.nodePlus ws leg K legs env i (.close a n p))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.close a n p))) envT)
      (Cat.nodePlus ws leg K legs env' i (.close a n p))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.close a n p))) envT') := by
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate]
  cases hl : legs a with
  | none => left; simp
  | some la =>
      cases hs : splitItems ws n la.2 with
      | none => left; simp [hs]
      | some c =>
          cases hs2 : splitItems ws (2 * (ws.word p).length) c.2 with
          | none => left; simp [hs, hs2]
          | some d =>
              have := optTSited_compLitR hi env env' envT envT' henv a
                (.tensor (Cat.idPorts ws (Cat.ports ws c.1))
                  (.tensor (.cap (Cat.flatAddr ws p, true)) (Cat.idPorts ws (Cat.ports ws d.2)))) _ rfl
              simpa [CExpr.tokens, tokens_idPorts, Option.map_eq_bind, hs, hs2] using this

/-- The frame of a rotation around an earlier node, with its tagged template. -/
theorem optTSited_rotFrame {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a : ℕ)
    (A1 A2 A3 A4 : CExpr P.R.signature) :
    OptTSited spec Site ((env a).map fun x => .comp A1 (.comp (.tensor A2 (.tensor x A3)) A4))
      (assemble (tagTm i (some [.inl (A1.tokens ++ A2.tokens), .inr a,
        .inl (A3.tokens ++ [tensTok, tensTok] ++ A4.tokens ++ [compTok, compTok])])) envT)
      ((env' a).map fun x => .comp A1 (.comp (.tensor A2 (.tensor x A3)) A4))
      (assemble (tagTm i (some [.inl (A1.tokens ++ A2.tokens), .inr a,
        .inl (A3.tokens ++ [tensTok, tensTok] ++ A4.tokens ++ [compTok, compTok])])) envT') := by
  rcases henv a with ⟨h1, h1'⟩ | ⟨x, X, x', X', h1, h2, h3, h4, hx⟩
  · left; simp [h1, h1']
  right
  have l1 := tsited_mapIdx (Site := Site) hi A1 (fun j _ => tagTok i 0 j) (fun _ _ => rfl)
  have l2 := tsited_mapIdx (Site := Site) hi A2 (fun j _ => tagTok i 0 (j + A1.tokens.length)) (fun _ _ => rfl)
  have l3 := tsited_mapIdx (Site := Site) hi A3 (fun j _ => tagTok i 2 j) (fun _ _ => rfl)
  have l4 := tsited_mapIdx (Site := Site) hi A4 (fun j _ => tagTok i 2 (j + (A3.tokens.length + 2)))
    (fun _ _ => rfl)
  have H := TSited.comp (tagTok i 2 (A3.tokens.length + 2 + A4.tokens.length + 1))
    (tagTok i 2 (A3.tokens.length + 2 + A4.tokens.length + 1)) l1
    (TSited.comp (tagTok i 2 (A3.tokens.length + 2 + A4.tokens.length))
      (tagTok i 2 (A3.tokens.length + 2 + A4.tokens.length))
      (TSited.tensor (tagTok i 2 (A3.tokens.length + 1)) (tagTok i 2 (A3.tokens.length + 1)) l2
        (TSited.tensor (tagTok i 2 A3.tokens.length) (tagTok i 2 A3.tokens.length) hx l3)) l4)
  refine ⟨_, _, _, _, by simp [h1], ?_, by simp [h3], ?_, H⟩
  · simp [tagTm, tagSegsFrom, assemble, h2, List.mapIdx_append, List.append_assoc]; ring_nf; simp
  · simp [tagTm, tagSegsFrom, assemble, h4, List.mapIdx_append, List.append_assoc]; ring_nf; simp

theorem optTSited_rotate {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a n : ℕ) :
    OptTSited spec Site (Cat.nodePlus ws leg K legs env i (.rotate a n))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.rotate a n))) envT)
      (Cat.nodePlus ws leg K legs env' i (.rotate a n))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.rotate a n))) envT') := by
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate]
  cases hl : legs a with
  | none => left; simp
  | some la =>
      cases hs : splitItems ws n la.2 with
      | none => left; simp [hs]
      | some c =>
          have := optTSited_rotFrame hi env env' envT envT' henv a
            (Cat.cupPorts ws (dualPorts (Cat.ports ws c.1))) (Cat.idPorts ws (dualPorts (Cat.ports ws c.1)))
            (Cat.idPorts ws (Cat.ports ws c.1))
            (.tensor (Cat.capPorts ws (Cat.ports ws c.1)) (Cat.idPorts ws (Cat.ports ws c.2 ++ Cat.ports ws c.1)))
          simpa [CExpr.tokens, tokens_idPorts, tokens_cupPorts, tokens_capPorts, Option.map_eq_bind, hs] using this

/-- The frame of a bend around an earlier node, with its tagged template. -/
theorem optTSited_bendFrame {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a : ℕ) (B1 B2 : CExpr P.R.signature) :
    OptTSited spec Site ((env a).map fun x => .comp B1 (.tensor B2 x))
      (assemble (tagTm i (some [.inl (B1.tokens ++ B2.tokens), .inr a, .inl [tensTok, compTok]])) envT)
      ((env' a).map fun x => .comp B1 (.tensor B2 x))
      (assemble (tagTm i (some [.inl (B1.tokens ++ B2.tokens), .inr a, .inl [tensTok, compTok]])) envT') := by
  rcases henv a with ⟨h1, h1'⟩ | ⟨x, X, x', X', h1, h2, h3, h4, hx⟩
  · left; simp [h1, h1']
  right
  have l1 := tsited_mapIdx (Site := Site) hi B1 (fun j _ => tagTok i 0 j) (fun _ _ => rfl)
  have l2 := tsited_mapIdx (Site := Site) hi B2 (fun j _ => tagTok i 0 (j + B1.tokens.length)) (fun _ _ => rfl)
  have H := TSited.comp (tagTok i 2 1) (tagTok i 2 1) l1 (TSited.tensor (tagTok i 2 0) (tagTok i 2 0) l2 hx)
  refine ⟨_, _, _, _, by simp [h1], ?_, by simp [h3], ?_, H⟩
  · simp [tagTm, tagSegsFrom, assemble, h2, List.mapIdx_append, List.append_assoc]
  · simp [tagTm, tagSegsFrom, assemble, h4, List.mapIdx_append, List.append_assoc]

theorem optTSited_bend {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (a n : ℕ) :
    OptTSited spec Site (Cat.nodePlus ws leg K legs env i (.bend a n))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.bend a n))) envT)
      (Cat.nodePlus ws leg K legs env' i (.bend a n))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.bend a n))) envT') := by
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate]
  cases hl : legs a with
  | none => left; simp
  | some la =>
      cases hs : splitItems ws n la.1 with
      | none => left; simp [hs]
      | some c =>
          have := optTSited_bendFrame hi env env' envT envT' henv a
            (.tensor (Cat.cupPorts ws (dualPorts (Cat.ports ws c.1))) (Cat.idPorts ws (Cat.ports ws c.2)))
            (Cat.idPorts ws (dualPorts (Cat.ports ws c.1)))
          simpa [CExpr.tokens, tokens_idPorts, tokens_cupPorts, Option.map_eq_bind, hs] using this

/-- The frame of a rotation of a map around its two sides and an earlier node, with its tags. -/
theorem tsited_rotMapFrame {i : ℕ} (hi : spec i = false) (idA cu idR idLt idPp idQ ca idJ : CExpr P.R.signature)
    {sL sL' sR sR' xJ xJ' : CExpr P.R.signature} {SL SL' SR SR' XJ XJ' : List CToken}
    (hL : TSited spec Site sL SL sL' SL') (hR : TSited spec Site sR SR sR' SR')
    (hJ : TSited spec Site xJ XJ xJ' XJ') :
    TSited spec Site
      (.comp (.tensor idA cu) (.comp (.tensor (.comp (.tensor idR sL) (.tensor sR idLt)) idPp)
        (.comp (.tensor idQ (.tensor xJ idPp)) ca)))
      ((idA.tokens ++ cu.tokens ++ [tensTok] ++ idR.tokens).mapIdx (fun j _ => tagTok i 0 j) ++ SL ++
        [tagTok i 2 0] ++ SR ++
        (idLt.tokens ++ [tensTok, compTok] ++ idPp.tokens ++ [tensTok] ++ idQ.tokens).mapIdx (fun j _ => tagTok i 4 j) ++
        XJ ++ (idPp.tokens ++ [tensTok, tensTok] ++ ca.tokens ++ [compTok, compTok, compTok]).mapIdx
          (fun j _ => tagTok i 6 j))
      (.comp (.tensor idA cu) (.comp (.tensor (.comp (.tensor idR sL') (.tensor sR' idLt)) idPp)
        (.comp (.tensor idQ (.tensor xJ' idPp)) ca)))
      ((idA.tokens ++ cu.tokens ++ [tensTok] ++ idR.tokens).mapIdx (fun j _ => tagTok i 0 j) ++ SL' ++
        [tagTok i 2 0] ++ SR' ++
        (idLt.tokens ++ [tensTok, compTok] ++ idPp.tokens ++ [tensTok] ++ idQ.tokens).mapIdx (fun j _ => tagTok i 4 j) ++
        XJ' ++ (idPp.tokens ++ [tensTok, tensTok] ++ ca.tokens ++ [compTok, compTok, compTok]).mapIdx
          (fun j _ => tagTok i 6 j)) := by
  have lit := fun (c : CExpr P.R.signature) (s k : ℕ) =>
    tsited_mapIdx (Site := Site) hi c (fun j _ => tagTok i s (j + k)) (fun _ _ => rfl)
  set a0 := idA.tokens.length
  set a1 := cu.tokens.length
  set a2 := idR.tokens.length
  set b0 := idLt.tokens.length
  set b1 := idPp.tokens.length
  set b2 := idQ.tokens.length
  set c1 := ca.tokens.length
  have H := TSited.comp (tagTok i 6 (b1 + 2 + c1 + 2)) (tagTok i 6 (b1 + 2 + c1 + 2))
    (TSited.tensor (tagTok i 0 (a0 + a1)) (tagTok i 0 (a0 + a1)) (lit idA 0 0) (lit cu 0 a0))
    (TSited.comp (tagTok i 6 (b1 + 2 + c1 + 1)) (tagTok i 6 (b1 + 2 + c1 + 1))
      (TSited.tensor (tagTok i 4 (b0 + 2 + b1)) (tagTok i 4 (b0 + 2 + b1))
        (TSited.comp (tagTok i 4 (b0 + 1)) (tagTok i 4 (b0 + 1))
          (TSited.tensor (tagTok i 2 0) (tagTok i 2 0) (lit idR 0 (a0 + a1 + 1)) hL)
          (TSited.tensor (tagTok i 4 b0) (tagTok i 4 b0) hR (lit idLt 4 0)))
        (lit idPp 4 (b0 + 2)))
      (TSited.comp (tagTok i 6 (b1 + 2 + c1)) (tagTok i 6 (b1 + 2 + c1))
        (TSited.tensor (tagTok i 6 (b1 + 1)) (tagTok i 6 (b1 + 1)) (lit idQ 4 (b0 + 2 + b1 + 1))
          (TSited.tensor (tagTok i 6 b1) (tagTok i 6 b1) hJ (lit idPp 6 0)))
        (lit ca 6 (b1 + 2))))
  convert H using 1 <;>
  · simp [List.mapIdx_append, List.append_assoc, a0, a1, a2, b0, b1, b2, c1]; ring_nf; simp

theorem sideSeg_cases_both (D : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ)
    (x x' : CExpr P.R.signature) :
    (Cat.sideSeg ws D ok wires tgtWires t = .inl (Cat.sideE ws D ok wires tgtWires x).tokens ∧
        Cat.sideE ws D ok wires tgtWires x' = Cat.sideE ws D ok wires tgtWires x) ∨
      (Cat.sideSeg ws D ok wires tgtWires t = .inr t ∧ Cat.sideE ws D ok wires tgtWires x = x ∧
        Cat.sideE ws D ok wires tgtWires x' = x') := by
  unfold PlusCatalogue.sideSeg PlusCatalogue.sideE
  cases ok
  · simp
  · cases h : Cat.sideIsCore ws D wires tgtWires
    · simp [sideCore_of_not_isCore Cat ws h]
    · simp [sideCore_of_isCore Cat ws h x' x, sideCore_of_isCore Cat ws h (.identity (0, false)) x]

theorem optTSited_rotMap {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (tR tL j k : ℕ) :
    OptTSited spec Site (Cat.nodePlus ws leg K legs env i (.rotMap tR tL j k))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.rotMap tR tL j k))) envT)
      (Cat.nodePlus ws leg K legs env' i (.rotMap tR tL j k))
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i (.rotMap tR tL j k))) envT') := by
  rcases henv tR with ⟨r1, r1'⟩ | ⟨xR, XR, xR', XR', r1, r2, r3, r4, hxR⟩
  · left; simp [PlusCatalogue.nodePlus, r1, r1']
  rcases henv tL with ⟨l1, l1'⟩ | ⟨xL, XL, xL', XL', l1, l2, l3, l4, hxL⟩
  · left; simp [PlusCatalogue.nodePlus, r1, r3, l1, l1']
  rcases henv j with ⟨j1, j1'⟩ | ⟨xJ, XJ, xJ', XJ', j1, j2, j3, j4, hxJ⟩
  · left; simp [PlusCatalogue.nodePlus, r1, r3, l1, l3, j1, j1']
  simp only [PlusCatalogue.nodePlus, PlusCatalogue.nodeTemplate, r1, r3, l1, l3, j1, j3, Option.bind_some]
  cases hR : legs tR with
  | none => left; simp [*]
  | some lR =>
  cases hL : legs tL with
  | none => left; simp [*]
  | some lL =>
  cases hJ : legs j with
  | none => left; simp [*]
  | some lJ =>
  cases s1 : splitItems ws k lJ.2 with
  | none => left; simp [*]
  | some cJ =>
  cases s2 : splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with
  | none => left; simp [*]
  | some cR =>
  cases s3 : splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with
  | none => left; simp [*]
  | some cL =>
  cases s4 : splitItems ws k lL.2 with
  | none => left; simp [*]
  | some cLt =>
  cases s5 : splitItems ws k lR.2 with
  | none => left; simp [*]
  | some cRt =>
  right
  simp only [Option.bind_some, Option.map_some, s1, s2, s3, s4, s5]
  -- the two sides
  have sideL : ∃ SL SL', TSited spec Site
      (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 xL) SL
      (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 xL') SL' ∧
      (((Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL) |>
        fun g => match g with | .inl L => some (L.mapIdx fun j _ => tagTok i 1 j) | .inr a => envT a) = some SL) ∧
      (((Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL) |>
        fun g => match g with | .inl L => some (L.mapIdx fun j _ => tagTok i 1 j) | .inr a => envT' a) = some SL') := by
    rcases sideSeg_cases_both Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL xL xL' with
      ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [e2, e1]
      exact ⟨_, _, tsited_mapIdx hi _ (fun j _ => tagTok i 1 j) (fun _ _ => rfl), rfl, rfl⟩
    · rw [e2, e3, e1]
      exact ⟨XL, XL', hxL, l2, l4⟩
  have sideR : ∃ SR SR', TSited spec Site
      (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 xR) SR
      (Cat.sideE ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 xR') SR' ∧
      (((Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR) |>
        fun g => match g with | .inl L => some (L.mapIdx fun j _ => tagTok i 3 j) | .inr a => envT a) = some SR) ∧
      (((Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR) |>
        fun g => match g with | .inl L => some (L.mapIdx fun j _ => tagTok i 3 j) | .inr a => envT' a) = some SR') := by
    rcases sideSeg_cases_both Cat ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR xR xR' with
      ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
    · rw [e2, e1]
      exact ⟨_, _, tsited_mapIdx hi _ (fun j _ => tagTok i 3 j) (fun _ _ => rfl), rfl, rfl⟩
    · rw [e2, e3, e1]
      exact ⟨XR, XR', hxR, r2, r4⟩
  obtain ⟨SL, SL', hSL, eL, eL'⟩ := sideL
  obtain ⟨SR, SR', hSR, eR, eR'⟩ := sideR
  have H := tsited_rotMapFrame hi (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1)))
    (Cat.cupPorts ws (dualPorts (Cat.ports ws cJ.1))) (Cat.idPorts ws (Cat.ports ws cR.1))
    (Cat.idPorts ws (Cat.ports ws cLt.2)) (Cat.idPorts ws (Cat.ports ws cJ.1))
    (Cat.idPorts ws (dualPorts (Cat.ports ws cJ.1)))
    (.tensor (Cat.capPorts ws (Cat.ports ws cJ.1)) (Cat.idPorts ws (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)))
    (Cat.idPorts ws (Cat.ports ws cJ.2 ++ Cat.ports ws cJ.1)) hSL hSR hxJ
  refine ⟨_, _, _, _, rfl, ?_, rfl, ?_, H⟩
  · simp only [tagTm, tagSegsFrom, assemble, Option.map_some, Option.bind_some, s1, s2, s3, s4, s5]
    generalize Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL = gL at eL ⊢
    generalize Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR = gR at eR ⊢
    cases gL <;> cases gR <;> simp only [Option.some.injEq] at eL eR <;>
      simp [eL, eR, j2, List.mapIdx_append, List.append_assoc, CExpr.tokens, tokens_idPorts,
        tokens_cupPorts, tokens_capPorts] <;> (try ring_nf) <;> (try simp)
  · simp only [tagTm, tagSegsFrom, assemble, Option.map_some, Option.bind_some, s1, s2, s3, s4, s5]
    generalize Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cL.1 cLt.2 tL = gL at eL' ⊢
    generalize Cat.sideSeg ws (dualPorts (Cat.ports ws cJ.1)) (cJ.1.all (itemIsNode ws)) cR.1 cRt.2 tR = gR at eR' ⊢
    cases gL <;> cases gR <;> simp only [Option.some.injEq] at eL' eR' <;>
      simp [eL', eR', j4, List.mapIdx_append, List.append_assoc, CExpr.tokens, tokens_idPorts,
        tokens_cupPorts, tokens_capPorts] <;> (try ring_nf) <;> (try simp)

/-- **The expansion of an ordinary node is related with its tags to itself over related environments.** -/
theorem optTSited_nodePlus {i : ℕ} (hi : spec i = false) (env env' : ℕ → Option (CExpr P.R.signature))
    (envT envT' : ℕ → Option (List CToken))
    (henv : ∀ a, OptTSited spec Site (env a) (envT a) (env' a) (envT' a)) (e : ENode)
    (hd : ∀ t w, e ≠ .detached t w) (hf : ∀ t s g, e ≠ .fixed t s g) (hm : ∀ t s g, e ≠ .fixedMap t s g) :
    OptTSited spec Site (Cat.nodePlus ws leg K legs env i e)
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i e)) envT)
      (Cat.nodePlus ws leg K legs env' i e)
      (assemble (tagTm i (Cat.nodeTemplate ws leg K legs i e)) envT') := by
  cases e with
  | fixed t s g => exact absurd rfl (hf t s g)
  | fixedMap t s g => exact absurd rfl (hm t s g)
  | detached t w => exact absurd rfl (hd t w)
  | juxt a b => exact optTSited_juxt env env' envT envT' henv a b
  | mtensor a b => exact optTSited_juxt env env' envT envT' henv a b
  | apply m a => exact optTSited_comp2 env env' envT envT' henv a m
  | mcomp a b => exact optTSited_comp2 env env' envT envT' henv a b
  | scalar c a =>
      rcases henv a with ⟨h1, h1'⟩ | ⟨x, X, x', X', h1, h2, h3, h4, hx⟩
      · exact Or.inl ⟨h1, h1'⟩
      · exact Or.inr ⟨x, X, x', X', h1, by simp [PlusCatalogue.nodeTemplate, tagTm, tagSegsFrom, assemble, h2], h3,
          by simp [PlusCatalogue.nodeTemplate, tagTm, tagSegsFrom, assemble, h4], hx⟩
  | cup p => exact optTSited_lit hi _ envT envT'
  | ident p => exact optTSited_lit hi _ envT envT'
  | transport p w inv => exact optTSited_lit hi _ envT envT'
  | placeCup p a n => exact optTSited_placeCup Cat ws leg K legs hi env env' envT envT' henv p a n
  | rotate a n => exact optTSited_rotate Cat ws leg K legs hi env env' envT envT' henv a n
  | close a n p => exact optTSited_close Cat ws leg K legs hi env env' envT envT' henv a n p
  | bend a n => exact optTSited_bend Cat ws leg K legs hi env env' envT envT' henv a n
  | rotMap tR tL j k => exact optTSited_rotMap Cat ws leg K legs hi env env' envT envT' henv tR tL j k

end Nodes

end SymPlGH.Paper.Section14Record
