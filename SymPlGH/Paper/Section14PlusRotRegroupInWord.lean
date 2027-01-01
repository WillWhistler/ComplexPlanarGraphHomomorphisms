module

public import SymPlGH.Paper.Section14PlusRotRegroupKeys

/-!
# The input of the disc of the map where the disc of a rotated form expands (proof of Lemma 14.36, with Lemma 14.43)

A composite expands only where the output word of its first arm is the input word of its second. So where the disc with
the seams of the map of a rotated form expands, the disc `dJ` of its map has the input word `sideTgt oR ++ sideTgt oL`
(`inWord_of_rotDisc'`): below an adjoint of an inclusion it is the target of the adjoints; with two identity sides it
is empty, read off the innermost wrap. Likewise where the regrouped disc expands (`inWord_of_rotRegroupedE`), from the
output words of its sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- The words of the expansion of an expression end at a given word. -/
def OutWord (c : CExpr P.R.signature) (V : List (Fin P.R.letters)) : Prop :=
  ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) c = some (⟨u, v, x⟩, p) → v = V

variable (Cat ws) in
/-- An expression expands. -/
def Exp (c : CExpr P.R.signature) : Prop := (CExpr.expandVars P.X (Cat.plusProgram ws) c).isSome

/-! ## The words of identities -/

variable (Cat ws) in
theorem words_identityP (p : ℕ × Bool) :
    Words P.X (Cat.plusProgram ws) (.identity p) (lw (portWordAt (Cat.plusProgram ws) p))
      (lw (portWordAt (Cat.plusProgram ws) p)) := by
  intro u v x q h
  simp only [CExpr.expandVars, Option.some.injEq] at h
  obtain ⟨rfl, rfl, -, -⟩ := expandPair_eq h
  exact ⟨rfl, rfl⟩

variable (Cat ws) in
theorem words_idPortsP : ∀ ps : List (ℕ × Bool),
    Words P.X (Cat.plusProgram ws) (Cat.idPorts ws ps) (lw (Cat.pws ws ps)) (lw (Cat.pws ws ps))
  | [] => by
      have h := words_identityP Cat ws (Cat.emptyAddr ws, false)
      rw [word_emptyPort] at h
      exact h
  | [p] => by
      have h := words_identityP Cat ws p
      have e : Cat.pws ws [p] = portWordAt (Cat.plusProgram ws) p := by simp [PlusCatalogue.pws]
      rw [e]
      exact h
  | p :: q :: ps => by
      have h := (words_identityP Cat ws p).tensor (words_idPortsP (q :: ps))
      rw [← List.map_append, ← pws_cons] at h
      exact h

variable (Cat ws) in
theorem words_wrapIP {w : Word} (hw : Cat.Listed w) :
    Words P.X (Cat.plusProgram ws) (flatten Cat ws (.ident w)) (lw w) (lw w) := by
  have h := words_idPortsP Cat ws (leafPorts Cat ws w)
  rwa [pws_leafPorts w hw] at h

/-! ## Composites and tensor products -/

theorem exp_comp {a b : CExpr P.R.signature} (h : Exp Cat ws (.comp a b)) : Exp Cat ws a ∧ Exp Cat ws b := by
  unfold Exp at *
  rcases e1 : CExpr.expandVars P.X (Cat.plusProgram ws) a with _ | A
  · rw [expandVars_comp_none_left e1] at h; simp at h
  rcases e2 : CExpr.expandVars P.X (Cat.plusProgram ws) b with _ | B
  · rw [expandVars_comp_none_right e2] at h; simp at h
  simp

theorem exp_tensor {a b : CExpr P.R.signature} (h : Exp Cat ws (.tensor a b)) : Exp Cat ws a ∧ Exp Cat ws b := by
  unfold Exp at *
  rcases e1 : CExpr.expandVars P.X (Cat.plusProgram ws) a with _ | A
  · rw [expandVars_tensor_none_left e1] at h; simp at h
  rcases e2 : CExpr.expandVars P.X (Cat.plusProgram ws) b with _ | B
  · rw [expandVars_tensor_none_right e2] at h; simp at h
  simp

theorem outWord_of_words {c : CExpr P.R.signature} {U V : List (Fin P.R.letters)}
    (h : Words P.X (Cat.plusProgram ws) c U V) : OutWord Cat ws c V :=
  fun u v x p hx => (h u v x p hx).2

theorem outWord_comp {a b : CExpr P.R.signature} {V : List (Fin P.R.letters)} (h : OutWord Cat ws b V) :
    OutWord Cat ws (.comp a b) V := by
  intro u w x p hx
  obtain ⟨v, x₁, x₂, p₁, p₂, -, e2, -, -⟩ := expandVars_comp_split hx
  exact h _ _ _ _ e2

theorem outWord_tensor {a b : CExpr P.R.signature} {V V' : List (Fin P.R.letters)} (ha : OutWord Cat ws a V)
    (hb : OutWord Cat ws b V') : OutWord Cat ws (.tensor a b) (V ++ V') := by
  intro u v x p hx
  obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, hu, hv, e1, e2, -, -⟩ := expandVars_tensor_split hx
  rw [← hv, ha _ _ _ _ e1, hb _ _ _ _ e2]

/-- **The second arm of an expanding composite starts at the output word of the first.** -/
theorem inWord_of_comp {a b : CExpr P.R.signature} {V : List (Fin P.R.letters)} (ha : OutWord Cat ws a V)
    (h : Exp Cat ws (.comp a b)) : InWord (Cat := Cat) (ws := ws) b V := by
  obtain ⟨⟨⟨u, w, x⟩, p⟩, hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨v, x₁, x₂, p₁, p₂, e1, e2, -, -⟩ := expandVars_comp_split hx
  intro u' v' x' p' hb
  rw [e2] at hb
  obtain ⟨h1, -⟩ := expandPair_eq (Option.some.inj hb)
  rw [← h1]
  exact ha _ _ _ _ e1

/-- An expanding composite starts where its first arm does. -/
theorem inWord_comp_left {a b : CExpr P.R.signature} {U : List (Fin P.R.letters)}
    (h : InWord (Cat := Cat) (ws := ws) (.comp a b) U) (hE : Exp Cat ws (.comp a b)) :
    InWord (Cat := Cat) (ws := ws) a U := by
  obtain ⟨⟨⟨u, w, x⟩, p⟩, hx⟩ := Option.isSome_iff_exists.mp hE
  obtain ⟨v, x₁, x₂, p₁, p₂, e1, e2, -, -⟩ := expandVars_comp_split hx
  intro u' v' x' p' ha
  rw [e1] at ha
  obtain ⟨h1, -⟩ := expandPair_eq (Option.some.inj ha)
  rw [← h1]
  exact h _ _ _ _ hx

theorem inWord_left_of_tensor {b c : CExpr P.R.signature} {W U : List (Fin P.R.letters)}
    (h : InWord (Cat := Cat) (ws := ws) (.tensor b c) (W ++ U)) (hc : InWord (Cat := Cat) (ws := ws) c U)
    (hE : Exp Cat ws (.tensor b c)) : InWord (Cat := Cat) (ws := ws) b W := by
  obtain ⟨⟨⟨u, v, x⟩, p⟩, hx⟩ := Option.isSome_iff_exists.mp hE
  obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, hu, hv, e1, e2, -, -⟩ := expandVars_tensor_split hx
  have h0 := h _ _ _ _ hx
  rw [← hu, hc _ _ _ _ e2] at h0
  have h1 : u₁ = W := List.append_cancel_right h0
  intro u' v' x' p' hb
  rw [e1] at hb
  obtain ⟨h2, -⟩ := expandPair_eq (Option.some.inj hb)
  rw [← h2, h1]

theorem inWord_right_of_tensor {b c : CExpr P.R.signature} {W U : List (Fin P.R.letters)}
    (h : InWord (Cat := Cat) (ws := ws) (.tensor b c) (W ++ U)) (hb : InWord (Cat := Cat) (ws := ws) b W)
    (hE : Exp Cat ws (.tensor b c)) : InWord (Cat := Cat) (ws := ws) c U := by
  obtain ⟨⟨⟨u, v, x⟩, p⟩, hx⟩ := Option.isSome_iff_exists.mp hE
  obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, hu, hv, e1, e2, -, -⟩ := expandVars_tensor_split hx
  have h0 := h _ _ _ _ hx
  rw [← hu, hb _ _ _ _ e1] at h0
  have h1 : u₂ = U := List.append_cancel_left h0
  intro u' v' x' p' hc
  rw [e2] at hc
  obtain ⟨h2, -⟩ := expandPair_eq (Option.some.inj hc)
  rw [← h2, h1]

theorem InWord.of_eq {c : CExpr P.R.signature} {U U' : List (Fin P.R.letters)}
    (h : InWord (Cat := Cat) (ws := ws) c U) (e : U = U') : InWord (Cat := Cat) (ws := ws) c U' := e ▸ h

theorem inWord_of_words {c : CExpr P.R.signature} {U V : List (Fin P.R.letters)}
    (h : Words P.X (Cat.plusProgram ws) c U V) : InWord (Cat := Cat) (ws := ws) c U :=
  fun u v x p hx => (h u v x p hx).1

/-! ## The discs of the construction -/

/-- **Below a local tensor**: where a construction (C1) with one disc expands, the disc expands and starts at the
output word of the local tensor. -/
theorem inWord_of_local {port : Word} {l : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    {V : List (Fin P.R.letters)}
    (h : Exp Cat ws (flatten Cat ws ((Disc.local port (some l) (.disc Δ .nil)).term (plusKinds Cat ws))))
    (hl : OutWord Cat ws (flatten Cat ws l) V) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) ∧
      InWord (Cat := Cat) (ws := ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) V := by
  simp only [Disc.term, Body.term, flatten] at h
  have hT := (exp_comp h).2
  have hI := inWord_of_comp hl h
  refine ⟨(exp_tensor hT).1, inWord_left_of_tensor (U := []) (hI.of_eq (by simp)) ?_ hT⟩
  exact inWord_of_words (words_wrapIP Cat ws (w := []) (by simp))

theorem exp_of_local {port : Word} {l : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (h : Exp Cat ws (flatten Cat ws ((Disc.local port (some l) (.disc Δ .nil)).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  simp only [Disc.term, Body.term, flatten] at h
  exact (exp_tensor (exp_comp h).2).1

theorem exp_of_wrap {port X : Word} {chi : Term Letter (Piece P)} {Δ : Disc Letter (Piece P)}
    (h : Exp Cat ws (flatten Cat ws ((Disc.wrap port X chi Δ).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  simp only [Disc.term, flatten] at h
  exact (exp_tensor (exp_tensor (exp_comp (exp_comp h).2).2).2).1

theorem exp_of_pairing {Δ : Disc Letter (Piece P)} {L Y R : Word} {p : Piece P}
    (h : Exp Cat ws (flatten Cat ws ((Disc.pairing Δ L Y R p).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  simp only [Disc.term, flatten] at h
  exact (exp_comp h).1

theorem exp_inclR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (h : Exp Cat ws (flatten Cat ws ((inclR oR oL Δ).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  rcases oR with _ | r
  · exact h
  · exact exp_of_local h

theorem exp_inclL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (h : Exp Cat ws (flatten Cat ws ((inclL Cat oR oL Δ).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  rcases oL with _ | l
  · exact h
  · exact exp_of_local h

theorem exp_adjL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P))
    (h : Exp Cat ws (flatten Cat ws ((adjL Cat oR oL Δ).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  rcases oL with _ | l
  · exact h
  · exact exp_of_local h

theorem exp_seamDisc (oR oL : Option (RotSide P)) (s : Option (RotSide P) × Option (RotSide P))
    (Δ : Disc Letter (Piece P))
    (h : Exp Cat ws (flatten Cat ws ((seamDisc Cat oR oL s Δ).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
  obtain ⟨sR, sL⟩ := s
  unfold seamDisc at h
  have h1 := exp_adjL oR sL _ h
  have h2 := exp_inclL oR sL _ h1
  have h3 : Exp Cat ws (flatten Cat ws ((seamInclR Cat oL sR Δ).term (plusKinds Cat ws))) := by
    rcases sR with _ | r
    · exact h2
    · exact exp_of_local h2
  rcases sR with _ | r
  · exact h3
  · exact exp_of_local h3

/-- **Inside the wraps**: where the wraps with the seams expand, so does the disc they wrap. -/
theorem exp_rotWraps' (oR oL : Option (RotSide P)) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)),
      Exp Cat ws (flatten Cat ws ((rotWraps' Cat ws oR oL ss Q Δ).term (plusKinds Cat ws))) →
        Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws)))
  | _, [], _, h => h
  | _, [_], _, h => exp_of_wrap h
  | ss, _ :: q' :: rest, Δ, h =>
      exp_rotWraps' oR oL ss.tail (q' :: rest) Δ (exp_seamDisc oR oL _ _ (exp_of_wrap h))

/-- **The innermost wrap with two identity sides**: the disc it wraps starts at the empty word. -/
theorem inWord_wrap_none (q : ℕ × Bool) (Δ : Disc Letter (Piece P)) (hq : Cat.Listed (Cat.pws ws [q]))
    (h : Exp Cat ws (flatten Cat ws ((rotWrap Cat ws none none q Δ).term (plusKinds Cat ws)))) :
    Exp Cat ws (flatten Cat ws (Δ.term (plusKinds Cat ws))) ∧
      InWord (Cat := Cat) (ws := ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) [] := by
  simp only [rotWrap, Disc.term, flatten] at h
  have hB := (exp_comp h).2
  have h0 := words_wrapIP Cat ws (w := []) (by simp)
  have hX := words_wrapIP Cat ws hq
  have hXd := words_idPortsP Cat ws (leafPorts Cat ws (dualStr (plusKinds Cat ws) (Cat.pws ws [q])))
  have wchi : Words P.X (Cat.plusProgram ws) (flatten Cat ws (rotChi Cat ws none none q))
      (lw (P := P) (Cat.pws ws [q])) (lw (P := P) (Cat.pws ws [q])) := by
    have a1 : Words P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident [])) (flatten Cat ws (.ident (Cat.pws ws [q]))))
        (lw (P := P) (Cat.pws ws [q])) (lw (P := P) (Cat.pws ws [q])) := by simpa using h0.tensor hX
    have a2 : Words P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident (Cat.pws ws [q]))) (flatten Cat ws (.ident [])))
        (lw (P := P) (Cat.pws ws [q])) (lw (P := P) (Cat.pws ws [q])) := by simpa using hX.tensor h0
    exact a1.comp a2
  have hI := inWord_of_comp (outWord_of_words (wchi.tensor hXd)) hB
  have hT := (exp_comp hB).2
  have hI2 := inWord_right_of_tensor hI (inWord_of_words hX) hT
  have hT2 := (exp_tensor hT).2
  refine ⟨(exp_tensor hT2).1, inWord_left_of_tensor (hI2.of_eq (by simp)) (inWord_of_words hXd) hT2⟩

theorem headD_none {ss : List (Option (RotSide P) × Option (RotSide P))} (h : ∀ x ∈ ss, x = (none, none)) :
    ss.headD (none, none) = (none, none) := by
  cases ss with
  | nil => rfl
  | cons s ss => exact h s (by simp)

/-- **The wraps with two identity sides**: where they expand, the disc they wrap starts at the empty word. -/
theorem inWord_rotWraps'_none :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (Δ : Disc Letter (Piece P)),
      (∀ x ∈ ss, x = (none, none)) → (∀ q ∈ Q, Cat.Listed (Cat.pws ws [q])) → Q ≠ [] →
      Exp Cat ws (flatten Cat ws ((rotWraps' Cat ws none none ss Q Δ).term (plusKinds Cat ws))) →
        InWord (Cat := Cat) (ws := ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) []
  | _, [], _, _, _, hne, _ => absurd rfl hne
  | _, [q], Δ, _, hq, _, h => (inWord_wrap_none q Δ (hq q (by simp)) h).2
  | ss, q :: q' :: rest, Δ, hs, hq, _, h => by
      have h1 := (inWord_wrap_none q _ (hq q (by simp)) h).1
      rw [headD_none hs] at h1
      exact inWord_rotWraps'_none ss.tail (q' :: rest) Δ (fun x hx => hs x (List.mem_of_mem_tail hx))
        (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (List.cons_ne_nil _ _) h1

/-! ## The disc with the seams -/

/-- **Where the disc with the seams of the map of a rotated form expands, the disc of its map starts at the targets of
the two sides.** -/
theorem inWord_of_rotDisc' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (dJ : Disc Letter (Piece P)) (hAR : Cat.Listed (rotSideColours Cat oR))
    (hTL : Cat.Listed (sideTgt oL))
    (outR : ∀ r, oR = some r → OutWord Cat ws r.adj.expr (lw r.adj.tgt))
    (outL : ∀ l, oL = some l → OutWord Cat ws l.adj.expr (lw l.adj.tgt))
    (hNN : oR = none → oL = none → (∀ x ∈ ss, x = (none, none)) ∧ ∀ q ∈ rotPorts Cat ws c₁, Cat.Listed (Cat.pws ws [q]))
    (h : Exp Cat ws (flatten Cat ws ((rotDisc' Cat ws oR oL ss c₁ c₂ dJ).term (plusKinds Cat ws)))) :
    InWord (Cat := Cat) (ws := ws) (flatten Cat ws (dJ.term (plusKinds Cat ws))) (lw (sideTgt oR ++ sideTgt oL)) := by
  unfold rotDisc' at h
  have h3 := exp_inclL oR oL _ (exp_inclR oR oL _ (exp_of_pairing h))
  have h4 := exp_rotWraps' oR oL ss _ _ h3
  have hI0 := words_wrapIP Cat ws (w := []) (by simp)
  rcases oR with _ | r <;> rcases oL with _ | l <;> simp only [adjL, adjR] at h3 h4
  · obtain ⟨hs, hq⟩ := hNN rfl rfl
    exact (inWord_rotWraps'_none ss _ dJ hs hq (rotPorts_ne_nil Cat ws c₁) h3).of_eq (by simp [sideTgt])
  · have hl : OutWord Cat ws (flatten Cat ws (.tensor (.ident (rotSideColours Cat none)) (.atom l.adj)))
        ([] ++ lw l.adj.tgt) := outWord_tensor (outWord_of_words hI0) (outL l rfl)
    exact ((inWord_of_local h4 hl).2).of_eq (by simp [sideTgt])
  · have hr : OutWord Cat ws (flatten Cat ws (.tensor (.atom r.adj) (.ident (sideTgt (P := P) none))))
        (lw r.adj.tgt ++ []) := outWord_tensor (outR r rfl) (outWord_of_words hI0)
    exact ((inWord_of_local h4 hr).2).of_eq (by simp [sideTgt])
  · have h5 := exp_of_local h4
    have hT := words_wrapIP Cat ws hTL
    have hr : OutWord Cat ws (flatten Cat ws (.tensor (.atom r.adj) (.ident (sideTgt (some l)))))
        (lw r.adj.tgt ++ lw (sideTgt (some l))) := outWord_tensor (outR r rfl) (outWord_of_words hT)
    exact ((inWord_of_local h5 hr).2).of_eq (by simp [sideTgt])

/-! ## The regrouped disc -/

/-- **The output word of the chain of a side**: the ports, then the target of its adjoint. -/
theorem outWord_rotChainE (s : Bool) (adj : Piece P) (hadj : OutWord Cat ws adj.expr (lw adj.tgt)) :
    ∀ (incl : Piece P) (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool)), ChainSeams ss Q → Q ≠ [] →
      OutWord Cat ws (rotChainE Cat ws s incl ss adj Q) (lw (Cat.pws ws Q) ++ lw adj.tgt)
  | _, _, [], _, hne => absurd rfl hne
  | incl, ss, [q], _, _ => by
      have hQ := words_idPortsP Cat ws [q]
      simp only [rotChainE, rotBlockE]
      exact outWord_comp (outWord_comp (outWord_comp (outWord_tensor (outWord_of_words hQ) hadj)))
  | incl, ss, q :: q' :: rest, hc, _ => by
      obtain ⟨⟨sm, hsm⟩, hc'⟩ := hc
      obtain ⟨s0, ss', rfl⟩ : ∃ s0 ss', ss = s0 :: ss' := by
        cases ss with
        | nil => simp at hsm
        | cons s0 ss' => exact ⟨s0, ss', rfl⟩
      simp only [List.head?_cons, Option.some.injEq] at hsm
      subst hsm
      have hQ := words_idPortsP Cat ws [q]
      have ih := outWord_rotChainE s adj hadj sm.incl ss' (q' :: rest) hc' (List.cons_ne_nil _ _)
      simp only [rotChainE]
      have := outWord_comp (a := .tensor (rotBlockE Cat ws s incl sm.adj q) (Cat.idPorts ws (q' :: rest)))
        (outWord_tensor (outWord_of_words hQ) ih)
      refine fun u v x p hx => (this u v x p hx).trans ?_
      rw [lw_pws_cons q (q' :: rest), List.append_assoc]

/-- **Where the regrouped disc expands, the disc of the map starts at the targets of the two sides.** -/
theorem inWord_of_rotRegroupedE (oR oL : Option (RotSide P)) (ssR ssL : List (Option (RotSide P)))
    (cJ cR cL cLt : List Item × List Item) (xD : CExpr P.R.signature)
    (hR : OutWord Cat ws (rotSideRegrouped Cat ws cJ.1 oR ssR)
      (lw (Cat.pws ws (dualPorts (Cat.ports ws cJ.1))) ++ lw (sideTgt oR)))
    (hML : lw (P := P) (Cat.pws ws (Cat.ports ws cLt.2)) = lw (sideTgt oL))
    (h : Exp Cat ws (rotRegroupedE Cat ws oR oL ssR ssL cJ cR cL cLt xD)) :
    InWord (Cat := Cat) (ws := ws) xD (lw (sideTgt oR ++ sideTgt oL)) := by
  simp only [rotRegroupedE] at h
  have h1 := (exp_comp h).2
  have hLt := words_idPortsP Cat ws (Cat.ports ws cLt.2)
  have hPp := words_idPortsP Cat ws (Cat.ports ws cJ.1)
  have hQp := words_idPortsP Cat ws (dualPorts (Cat.ports ws cJ.1))
  have oG := outWord_tensor (outWord_comp (a := .tensor (Cat.idPorts ws (Cat.ports ws cR.1))
    (rotSideRegrouped Cat ws cJ.1 oL ssL)) (outWord_tensor hR (outWord_of_words hLt)))
    (outWord_of_words hPp)
  have hI := inWord_comp_left (inWord_of_comp oG h1) (exp_comp h1).2
  have hT := (exp_comp (exp_comp h1).2).1
  have hI2 := inWord_right_of_tensor
    (U := lw (sideTgt oR) ++ (lw (P := P) (Cat.pws ws (Cat.ports ws cLt.2)) ++ lw (P := P) (Cat.pws ws (Cat.ports ws cJ.1))))
    (hI.of_eq (by simp only [List.append_assoc])) (inWord_of_words hQp) hT
  have hI3 := inWord_left_of_tensor (W := lw (sideTgt oR) ++ lw (sideTgt oL))
    (hI2.of_eq (by rw [hML, ← List.append_assoc])) (inWord_of_words hPp) (exp_tensor hT).2
  exact hI3.of_eq (by simp)

end SymPlGH.Paper.Section14Composite
