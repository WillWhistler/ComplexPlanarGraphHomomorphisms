module

public import SymPlGH.Paper.Section14PlusRotRegroupWraps
public import SymPlGH.Paper.Section14PlusTextDiscKeysCount

/-!
# The regrouping of the wraps, by induction on the ports (proof of Lemma 14.36, with Lemma 14.43)

`sideChainE o ss Q` is the colour wires of the side `o` crossing the ports `Q`, the first port first, with the seams
`ss` between the ports; `rotWrapsRegrouped` is the cup of the string of `Q`, the left side crossing `Q`, then the right
side, then the disc inside. The wraps with the seams (`rotWraps'`) agree with their regrouping (`deq_rotWraps`), each
port by `deq_step`, under the conditions on the ports (`RotPortOK`), on the seams (`SeamOK`) and on the cups (`CupsOK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} (Dt : PTData P.R.signature d)

/-- **A side crossing the ports**, the first port first, with the seams between the ports. -/
def sideChainE (o : Option (RotSide P)) : List (Option (RotSide P)) → List (ℕ × Bool) → CExpr P.R.signature
  | _, [] => flatten Cat ws (.ident [])
  | _, [q] => flatten Cat ws (sideChi Cat ws q o)
  | ss, q :: q' :: rest => .comp (.tensor (flatten Cat ws (sideChi Cat ws q o)) (Cat.idPorts ws (q' :: rest)))
      (.tensor (Cat.idPorts ws [q]) (.comp (.tensor (sideSeamE Cat ws (ss.headD none)) (Cat.idPorts ws (q' :: rest)))
        (sideChainE o ss.tail (q' :: rest))))

/-- The keys of a side crossing the ports: those of its seams, from the seam `m` on. -/
def sideChainK (ka ki : ℕ → List PlusVarKey) : List (Option (RotSide P)) → List (ℕ × Bool) → ℕ → List PlusVarKey
  | _, [], _ => []
  | _, [_], _ => []
  | ss, _ :: q' :: rest, m => sideSeamK (ka m) (ki m) (ss.headD none) ++ sideChainK ka ki ss.tail (q' :: rest) (m + 1)

/-- The keys of the wraps with the seams, from the seam `m` on: at each seam those of the left side, then those of the
right side. -/
def wrapsK (kaR kiR kaL kiL : ℕ → List PlusVarKey) :
    List (Option (RotSide P) × Option (RotSide P)) → List (ℕ × Bool) → ℕ → List PlusVarKey
  | _, [], _ => []
  | _, [_], _ => []
  | ss, _ :: q' :: rest, m => sideSeamK (kaL m) (kiL m) (ss.headD (none, none)).2 ++
      sideSeamK (kaR m) (kiR m) (ss.headD (none, none)).1 ++ wrapsK kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1)

/-- **The regrouped wraps**: the cup of the string of the ports, the left side crossing the ports, then the right side,
then the disc inside. -/
def rotWrapsRegrouped (oR oL : Option (RotSide P)) (ssR ssL : List (Option (RotSide P))) (Q : List (ℕ × Bool))
    (inner : CExpr P.R.signature) : CExpr P.R.signature :=
  .comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR ++ rotSideColours Cat oL))) (Cat.cupPorts ws Q))
    (.comp (.tensor (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideChainE Cat ws oL ssL Q))
        (.tensor (sideChainE Cat ws oR ssR Q) (flatten Cat ws (.ident (rotSideColours Cat oL)))))
        (Cat.idPorts ws (dualPorts Q)))
      (.tensor (Cat.idPorts ws Q) (.tensor inner (Cat.idPorts ws (dualPorts Q)))))

/-- **The conditions at a port**: the cup of its string is its genuine cup, its string is listed, the crossings of the
two sides with it have their words and no keys, and those of the left side commute with the left action and keep the
permutation of their words. -/
def RotPortOK (oR oL : Option (RotSide P)) (q : ℕ × Bool) : Prop :=
  DEq Dt P.X (Cat.plusProgram ws) (Cat.cupPorts ws (leafPorts Cat ws (Cat.pws ws [q]))) [] (.cup q) [] ∧
  Cat.Listed (Cat.pws ws [q]) ∧
  Words P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oL))
    (lw (rotSideColours Cat oL) ++ lw (Cat.pws ws [q])) (lw (Cat.pws ws [q]) ++ lw (rotSideColours Cat oL)) ∧
  KOk P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oL)) [] ∧
  Words P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oR))
    (lw (rotSideColours Cat oR) ++ lw (Cat.pws ws [q])) (lw (Cat.pws ws [q]) ++ lw (rotSideColours Cat oR)) ∧
  KOk P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oR)) [] ∧
  LCc Dt P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oL)) [] ∧
  UTc Dt P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q oL))

/-- **The conditions at a seam** `m`: the keys of the adjoint and of the inclusion of each side fit, their words pass
through a middle word, a side without a seam has no colour wires, the seam of the left side commutes with the left
action and keeps the permutation of its words, and the seams are right-linear. -/
def SeamOK (oR oL : Option (RotSide P)) (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (s : Option (RotSide P) × Option (RotSide P)) (m : ℕ) : Prop :=
  (∀ sm, s.2 = some sm → KOk P.X (Cat.plusProgram ws) sm.adj.expr (kaL m) ∧
    KOk P.X (Cat.plusProgram ws) sm.incl.expr (kiL m) ∧ ∃ M, Words P.X (Cat.plusProgram ws) sm.adj.expr
      (lw (rotSideColours Cat oL)) M ∧ Words P.X (Cat.plusProgram ws) sm.incl.expr M (lw (rotSideColours Cat oL))) ∧
  (∀ sm, s.1 = some sm → KOk P.X (Cat.plusProgram ws) sm.adj.expr (kaR m) ∧
    KOk P.X (Cat.plusProgram ws) sm.incl.expr (kiR m) ∧ ∃ M, Words P.X (Cat.plusProgram ws) sm.adj.expr
      (lw (rotSideColours Cat oR)) M ∧ Words P.X (Cat.plusProgram ws) sm.incl.expr M (lw (rotSideColours Cat oR))) ∧
  (s.2 = none → rotSideColours Cat oL = []) ∧ (s.1 = none → rotSideColours Cat oR = []) ∧
  LCc Dt P.X (Cat.plusProgram ws) (sideSeamE Cat ws s.2) (sideSeamK (kaL m) (kiL m) s.2) ∧
  UTc Dt P.X (Cat.plusProgram ws) (sideSeamE Cat ws s.2) ∧
  RLc Dt P.X (Cat.plusProgram ws) (sideSeamE Cat ws s.1) (sideSeamK (kaR m) (kiR m) s.1) ∧
  RLc Dt P.X (Cat.plusProgram ws) (sideSeamE Cat ws s.2) (sideSeamK (kaL m) (kiL m) s.2)

/-- The conditions at all ports and seams of the wraps, from the seam `m` on. -/
def WrapsOK (oR oL : Option (RotSide P)) (kaR kiR kaL kiL : ℕ → List PlusVarKey) :
    List (Option (RotSide P) × Option (RotSide P)) → List (ℕ × Bool) → ℕ → Prop
  | _, [], _ => True
  | _, [q], _ => RotPortOK Cat ws Dt oR oL q
  | ss, q :: q' :: rest, m => RotPortOK Cat ws Dt oR oL q ∧ SeamOK Cat ws Dt oR oL kaR kiR kaL kiL (ss.headD (none, none)) m ∧
      WrapsOK oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1)

/-- **The conditions on the cups** of all lists of ports: their words, no keys, commuting with the left action and
keeping the permutation of their words. -/
def CupsOK : Prop :=
  ∀ ps : List (ℕ × Bool), Words P.X (Cat.plusProgram ws) (Cat.cupPorts ws ps) [] (lw (Cat.pws ws ps) ++
    lw (Cat.pws ws (dualPorts ps))) ∧ KOk P.X (Cat.plusProgram ws) (Cat.cupPorts ws ps) [] ∧
    LCc Dt P.X (Cat.plusProgram ws) (Cat.cupPorts ws ps) [] ∧ UTc Dt P.X (Cat.plusProgram ws) (Cat.cupPorts ws ps)

variable {Cat ws Dt}

/-- Words read through equalities. -/
theorem Words.of_eq {c : CExpr P.R.signature} {U V U' V' : List (Fin P.R.letters)}
    (h : Words P.X (Cat.plusProgram ws) c U V) (hU : U = U') (hV : V = V') : Words P.X (Cat.plusProgram ws) c U' V' := by
  subst hU hV; exact h

theorem KOk.of_eq {c : CExpr P.R.signature} {k k' : List PlusVarKey} (h : KOk P.X (Cat.plusProgram ws) c k)
    (hk : k = k') : KOk P.X (Cat.plusProgram ws) c k' := hk ▸ h

theorem LCc.of_eq {c : CExpr P.R.signature} {k k' : List PlusVarKey} (h : LCc Dt P.X (Cat.plusProgram ws) c k)
    (hk : k = k') : LCc Dt P.X (Cat.plusProgram ws) c k' := hk ▸ h

theorem RLc.of_eq {c : CExpr P.R.signature} {k k' : List PlusVarKey} (h : RLc Dt P.X (Cat.plusProgram ws) c k)
    (hk : k = k') : RLc Dt P.X (Cat.plusProgram ws) c k' := hk ▸ h

theorem lw_pws_cons (q : ℕ × Bool) (ps : List (ℕ × Bool)) :
    lw (P := P) (Cat.pws ws (q :: ps)) = lw (P := P) (Cat.pws ws [q]) ++ lw (P := P) (Cat.pws ws ps) := by
  simp [PlusCatalogue.pws]

/-- The identity of the empty word has no keys and the empty words. -/
theorem words_ident_nil : Words P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [] [] := by
  intro u v x p h
  have h' : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) =
      some (⟨lw (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)),
        lw (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)), Expr.id _⟩, []) := rfl
  rw [h', Option.some.injEq] at h
  obtain ⟨rfl, rfl, -, -⟩ := expandPair_eq h
  rw [word_emptyPort]
  exact ⟨rfl, rfl⟩

theorem kOk_ident_nil : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [] := by
  intro E ps h
  have h' : CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) =
      some (⟨lw (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)),
        lw (portWordAt (Cat.plusProgram ws) (Cat.emptyAddr ws, false)), Expr.id _⟩, []) := rfl
  rw [h', Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]
  rfl

/-- The words of the seam of one side. -/
theorem words_sideSeamE {s : Option (RotSide P)} {A : Word}
    (hw : ∀ sm, s = some sm → ∃ M, Words P.X (Cat.plusProgram ws) sm.adj.expr (lw A) M ∧
      Words P.X (Cat.plusProgram ws) sm.incl.expr M (lw A)) (hn : s = none → A = []) :
    Words P.X (Cat.plusProgram ws) (sideSeamE Cat ws s) (lw A) (lw A) := by
  rcases s with _ | sm
  · rw [hn rfl]
    exact words_ident_nil
  · obtain ⟨M, h1, h2⟩ := hw sm rfl
    exact h1.comp h2

/-- The keys of the seam of one side fit it. -/
theorem kOk_sideSeamE {s : Option (RotSide P)} {ka ki : List PlusVarKey}
    (hk : ∀ sm, s = some sm → KOk P.X (Cat.plusProgram ws) sm.adj.expr ka ∧ KOk P.X (Cat.plusProgram ws) sm.incl.expr ki) :
    KOk P.X (Cat.plusProgram ws) (sideSeamE Cat ws s) (sideSeamK ka ki s) := by
  rcases s with _ | sm
  · exact kOk_ident_nil
  · obtain ⟨h1, h2⟩ := hk sm rfl
    exact h1.comp h2

theorem headD_map_fst (ss : List (Option (RotSide P) × Option (RotSide P))) :
    (ss.map Prod.fst).headD none = (ss.headD (none, none)).1 := by
  cases ss <;> rfl

theorem headD_map_snd (ss : List (Option (RotSide P) × Option (RotSide P))) :
    (ss.map Prod.snd).headD none = (ss.headD (none, none)).2 := by
  cases ss <;> rfl

variable (Cat ws Dt) in
/-- **The left side crossing the ports**: its keys fit, its words, and it commutes with the left action and keeps the
permutation of its words. -/
theorem sideChainL_ok (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) (oR oL : Option (RotSide P))
    (kaR kiR kaL kiL : ℕ → List PlusVarKey) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), Q ≠ [] →
      WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss Q m →
      KOk P.X (Cat.plusProgram ws) (sideChainE Cat ws oL (ss.map Prod.snd) Q)
          (sideChainK kaL kiL (ss.map Prod.snd) Q m) ∧
        Words P.X (Cat.plusProgram ws) (sideChainE Cat ws oL (ss.map Prod.snd) Q)
          (lw (rotSideColours Cat oL) ++ lw (Cat.pws ws Q)) (lw (Cat.pws ws Q) ++ lw (rotSideColours Cat oL)) ∧
        LCc Dt P.X (Cat.plusProgram ws) (sideChainE Cat ws oL (ss.map Prod.snd) Q)
          (sideChainK kaL kiL (ss.map Prod.snd) Q m) ∧
        UTc Dt P.X (Cat.plusProgram ws) (sideChainE Cat ws oL (ss.map Prod.snd) Q)
  | _, [], _, h, _ => absurd rfl h
  | _, [q], _, _, h => by
      obtain ⟨-, -, hw, hk, -, -, hl, hu⟩ := h
      exact ⟨hk, hw, hl, hu⟩
  | ss, q :: q' :: rest, m, _, h => by
      obtain ⟨hq, hs, hrest⟩ := h
      obtain ⟨-, -, hw, hk, -, -, hl, hu⟩ := hq
      obtain ⟨hsL, -, hLn, -, hsLC, hsUT, -, -⟩ := hs
      obtain ⟨ihk, ihw, ihl, ihu⟩ := sideChainL_ok hP oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1)
        (List.cons_ne_nil _ _) hrest
      have hIr := unitOn_idPorts (Dt := Dt) Cat ws (q' :: rest)
      have hIq := unitOn_idPorts (Dt := Dt) Cat ws [q]
      have hsw := words_sideSeamE (fun sm h => (hsL sm h).2.2) hLn
      have hsk := kOk_sideSeamE (ka := kaL m) (ki := kiL m) (fun sm h => ⟨(hsL sm h).1, (hsL sm h).2.1⟩)
      rw [List.map_tail] at ihk ihw ihl ihu
      simp only [sideChainE, sideChainK, headD_map_snd, List.map_tail]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine KOk.of_eq (KOk.comp (hk.tensor_unit hIr) ((hsk.tensor_unit hIr |>.comp ihk).unit_tensor hIq)) ?_
        simp
      · have w1 := hw.tensor hIr.words
        have w2 := hIq.words.tensor ((hsw.tensor hIr.words).comp ihw)
        refine Words.of_eq (w1.comp (Words.of_eq w2 (by simp) rfl)) ?_ ?_
        · simp [PlusCatalogue.pws]
        · simp [PlusCatalogue.pws]
      · have l1 := LCc.tensor hP hl hIr.lcc hIr.utc hk
        have l2 := LCc.comp (LCc.tensor hP hsLC hIr.lcc hIr.utc hsk) ihl (KOk.tensor hsk hIr.kOk)
        have l3 := LCc.tensor hP hIq.lcc l2 ((hsUT.tensor hIr.utc).comp ihu) hIq.kOk
        exact LCc.of_eq (LCc.comp l1 l3 (KOk.tensor hk hIr.kOk)) (by simp)
      · exact (hu.tensor hIr.utc).comp (hIq.utc.tensor ((hsUT.tensor hIr.utc).comp ihu))

variable (Cat ws Dt) in
/-- **The keys of the right side crossing the ports fit it.** -/
theorem sideChainR_kOk (oR oL : Option (RotSide P)) (kaR kiR kaL kiL : ℕ → List PlusVarKey) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), Q ≠ [] →
      WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss Q m →
      KOk P.X (Cat.plusProgram ws) (sideChainE Cat ws oR (ss.map Prod.fst) Q)
          (sideChainK kaR kiR (ss.map Prod.fst) Q m)
  | _, [], _, h, _ => absurd rfl h
  | _, [q], _, _, h => h.2.2.2.2.2.1
  | ss, q :: q' :: rest, m, _, h => by
      obtain ⟨hq, hs, hrest⟩ := h
      have hk := hq.2.2.2.2.2.1
      obtain ⟨-, hsR, -⟩ := hs
      have ihk := sideChainR_kOk oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) (List.cons_ne_nil _ _) hrest
      have hIr := unitOn_idPorts (Dt := Dt) Cat ws (q' :: rest)
      have hIq := unitOn_idPorts (Dt := Dt) Cat ws [q]
      have hsk := kOk_sideSeamE (ka := kaR m) (ki := kiR m) (fun sm h => ⟨(hsR sm h).1, (hsR sm h).2.1⟩)
      rw [List.map_tail] at ihk
      simp only [sideChainE, sideChainK, headD_map_fst]
      exact KOk.of_eq (KOk.comp (hk.tensor_unit hIr) ((hsk.tensor_unit hIr |>.comp ihk).unit_tensor hIq)) (by simp)

/-- Keys fit an expression when there are as many as it counts variables. -/
theorem kOk_of_count {c : CExpr P.R.signature} {k : List PlusVarKey} (h : k.length = plusVarCount c) :
    KOk P.X (Cat.plusProgram ws) c k := by
  intro E ps he
  rw [h, plusVarCount_expandVars P.X (Cat.plusProgram ws) c he]

/-- The keys of the seam with its local tensors fit it. -/
theorem kOk_seamDisc (oR oL sR sL : Option (RotSide P)) (W : Disc Letter (Piece P))
    (kW kaR kiR kaL kiL : List PlusVarKey)
    (hW : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (W.term (plusKinds Cat ws))) kW)
    (hIR : ∃ w, UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (rotSideColours Cat oR))) w)
    (hIL : ∃ w, UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (rotSideColours Cat oL))) w)
    (hsL : ∀ sm, sL = some sm → KOk P.X (Cat.plusProgram ws) sm.adj.expr kaL ∧
      KOk P.X (Cat.plusProgram ws) sm.incl.expr kiL)
    (hsR : ∀ sm, sR = some sm → KOk P.X (Cat.plusProgram ws) sm.adj.expr kaR ∧
      KOk P.X (Cat.plusProgram ws) sm.incl.expr kiR) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((seamDisc Cat oR oL (sR, sL) W).term (plusKinds Cat ws)))
      (sideSeamK kaL kiL sL ++ sideSeamK kaR kiR sR ++ kW) := by
  obtain ⟨wR, hR⟩ := hIR
  obtain ⟨wL, hL⟩ := hIL
  have h0 : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (.ident ([] : Word))) [] := kOk_ident_nil
  rcases sR with _ | r <;> rcases sL with _ | l
  · exact KOk.of_eq hW (by simp [sideSeamK])
  · obtain ⟨k1, k2⟩ := hsL l rfl
    have : KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((seamDisc Cat oR oL (none, some l) W).term
        (plusKinds Cat ws))) (kaL ++ ((kiL ++ (kW ++ [])) ++ [])) :=
      (k1.unit_tensor hR).comp (KOk.tensor ((k2.unit_tensor hR).comp (KOk.tensor hW h0)) h0)
    exact KOk.of_eq this (by simp [sideSeamK])
  · obtain ⟨k1, k2⟩ := hsR r rfl
    have : KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((seamDisc Cat oR oL (some r, none) W).term
        (plusKinds Cat ws))) (kaR ++ ((kiR ++ (kW ++ [])) ++ [])) :=
      (k1.tensor_unit hL).comp (KOk.tensor ((k2.tensor_unit hL).comp (KOk.tensor hW h0)) h0)
    exact KOk.of_eq this (by simp [sideSeamK])
  · obtain ⟨k1, k2⟩ := hsL l rfl
    obtain ⟨k3, k4⟩ := hsR r rfl
    have : KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((seamDisc Cat oR oL (some r, some l) W).term
        (plusKinds Cat ws))) (kaL ++ ((kiL ++ ((kaR ++ ((kiR ++ (kW ++ [])) ++ [])) ++ [])) ++ [])) :=
      (k1.unit_tensor hR).comp (KOk.tensor ((k2.unit_tensor hR).comp (KOk.tensor ((k3.tensor_unit hL).comp
        (KOk.tensor ((k4.tensor_unit hL).comp (KOk.tensor hW h0)) h0)) h0)) h0)
    exact KOk.of_eq this (by simp [sideSeamK])

/-- The dual of the string of a port is the string of the flipped port. -/
theorem lw_dualStr_port (q : ℕ × Bool) :
    lw (P := P) (dualStr (plusKinds Cat ws) (Cat.pws ws [q])) = lw (P := P) (Cat.pws ws [(q.1, !q.2)]) := by
  rw [dualStr_eq, ← pws_dualPorts]
  rfl

/-- The words of the expansion of an expression start at the words of the expansion of its first arm. -/
theorem inWord_comp {c₁ c₂ : CExpr P.R.signature} {U : List (Fin P.R.letters)}
    (h : ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) c₁ = some (⟨u, v, x⟩, p) → u = U) :
    ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) (.comp c₁ c₂) = some (⟨u, v, x⟩, p) → u = U := by
  intro u w x p he
  obtain ⟨v, x₁, x₂, p₁, p₂, e1, -, -, -⟩ := expandVars_comp_split he
  exact h _ _ _ _ e1

variable (Cat ws Dt) in
/-- **The wraps by one port** agree with their regrouping. -/
theorem deq_wraps_one (hcups : CupsOK Cat ws Dt) (oR oL : Option (RotSide P))
    (hAR : Cat.Listed (rotSideColours Cat oR)) (hAL : Cat.Listed (rotSideColours Cat oL))
    (q : ℕ × Bool) (hq : RotPortOK Cat ws Dt oR oL q) (Δ : Disc Letter (Piece P)) (kΔ : List PlusVarKey)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ)
    (ssR ssL : List (Option (RotSide P))) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWrap Cat ws oR oL q Δ).term (plusKinds Cat ws))) kΔ ∧
    (∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws)
      (flatten Cat ws ((rotWrap Cat ws oR oL q Δ).term (plusKinds Cat ws))) = some (⟨u, v, x⟩, p) →
        u = lw (rotSideColours Cat oR ++ rotSideColours Cat oL)) ∧
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWrap Cat ws oR oL q Δ).term (plusKinds Cat ws))) kΔ
      (rotWrapsRegrouped Cat ws oR oL ssR ssL [q] (flatten Cat ws (Δ.term (plusKinds Cat ws)))) kΔ := by
  obtain ⟨hcup, hlq, -, kchiL, -, kchiR, -, -⟩ := hq
  obtain ⟨wcupX, kcupX, -, -⟩ := hcups (leafPorts Cat ws (Cat.pws ws [q]))
  have hlA : Cat.Listed (rotSideColours Cat oR ++ rotSideColours Cat oL) := by simp [hAR, hAL]
  have hIA := unitOn_wrapI (Dt := Dt) Cat ws hlA
  have hIAR := unitOn_wrapI (Dt := Dt) Cat ws hAR
  have hIAL := unitOn_wrapI (Dt := Dt) Cat ws hAL
  have hIX := unitOn_wrapI (Dt := Dt) Cat ws hlq
  have hlXd : Cat.Listed (dualStr (plusKinds Cat ws) (Cat.pws ws [q])) := by
    rw [dualStr_eq]; exact listed_dual_of hlq
  have hIXd := unitOn_wrapI (Dt := Dt) Cat ws hlXd
  have hJX := unitOn_idPorts (Dt := Dt) Cat ws [q]
  have hJXd := unitOn_idPorts (Dt := Dt) Cat ws (dualPorts [q])
  have eXd : lw (P := P) (dualStr (plusKinds Cat ws) (Cat.pws ws [q])) = lw (P := P) (Cat.pws ws (dualPorts [q])) :=
    lw_dualStr_port q
  rw [← eXd] at hJXd
  have kchi : KOk P.X (Cat.plusProgram ws) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR)))
      (flatten Cat ws (sideChi Cat ws q oL))) (.tensor (flatten Cat ws (sideChi Cat ws q oR))
        (flatten Cat ws (.ident (rotSideColours Cat oL))))) [] :=
    (kchiL.unit_tensor hIAR).comp (kchiR.tensor_unit hIAL)
  have kA : KOk P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR ++
      rotSideColours Cat oL))) (Cat.cupPorts ws (leafPorts Cat ws (Cat.pws ws [q])))) [] := kcupX.unit_tensor hIA
  have kB : KOk P.X (Cat.plusProgram ws) (.tensor (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR)))
      (flatten Cat ws (sideChi Cat ws q oL))) (.tensor (flatten Cat ws (sideChi Cat ws q oR))
        (flatten Cat ws (.ident (rotSideColours Cat oL))))) (flatten Cat ws (.ident (dualStr (plusKinds Cat ws)
          (Cat.pws ws [q]))))) [] := kchi.tensor_unit hIXd
  refine ⟨?_, ?_, ?_⟩
  · exact KOk.of_eq (kA.comp (kB.comp ((hΔ.tensor_unit hIXd).unit_tensor hIX))) (by simp)
  · apply inWord_comp
    intro u v x p h
    have := (hIA.words.tensor wcupX) u v x p h
    rw [this.1, List.append_nil]
  · have dA : DEq Dt P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR ++
        rotSideColours Cat oL))) (Cat.cupPorts ws (leafPorts Cat ws (Cat.pws ws [q])))) []
        (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR ++ rotSideColours Cat oL))) (.cup q)) [] :=
      hcup.unit_tensor hIA
    have dB := deq_tensor (DEq.refl _ []) (deq_unit hIXd hJXd) kchi kchi
    have dC := deq_tensor (deq_unit hIX hJX) (deq_tensor (DEq.refl _ kΔ) (deq_unit hIXd hJXd) hΔ hΔ) hIX.kOk hJX.kOk
    have kB' : KOk P.X (Cat.plusProgram ws) (.tensor (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR)))
        (flatten Cat ws (sideChi Cat ws q oL))) (.tensor (flatten Cat ws (sideChi Cat ws q oR))
          (flatten Cat ws (.ident (rotSideColours Cat oL))))) (Cat.idPorts ws (dualPorts [q]))) [] :=
      kchi.tensor_unit hJXd
    have kA' : KOk P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR ++
        rotSideColours Cat oL))) (.cup q)) [] :=
      KOk.unit_tensor hIA (kOk_of_count (by rfl))
    exact (deq_comp dA (deq_comp dB dC kB kB') kA kA').keys (by simp) (by simp)

theorem sideChainE_cons_map (o : Option (RotSide P)) (f : Option (RotSide P) × Option (RotSide P) → Option (RotSide P))
    (hf : f (none, none) = none) (ss : List (Option (RotSide P) × Option (RotSide P))) (q q' : ℕ × Bool)
    (rest : List (ℕ × Bool)) :
    sideChainE Cat ws o (ss.map f) (q :: q' :: rest) =
      .comp (.tensor (flatten Cat ws (sideChi Cat ws q o)) (Cat.idPorts ws (q' :: rest)))
        (.tensor (Cat.idPorts ws [q]) (.comp (.tensor (sideSeamE Cat ws (f (ss.headD (none, none))))
          (Cat.idPorts ws (q' :: rest))) (sideChainE Cat ws o (ss.tail.map f) (q' :: rest)))) := by
  cases ss with
  | nil => simp [sideChainE, hf]
  | cons s ss => rfl

theorem sideChainK_cons_map (ka ki : ℕ → List PlusVarKey)
    (f : Option (RotSide P) × Option (RotSide P) → Option (RotSide P)) (hf : f (none, none) = none)
    (ss : List (Option (RotSide P) × Option (RotSide P))) (q q' : ℕ × Bool) (rest : List (ℕ × Bool)) (m : ℕ) :
    sideChainK ka ki (ss.map f) (q :: q' :: rest) m =
      sideSeamK (ka m) (ki m) (f (ss.headD (none, none))) ++ sideChainK ka ki (ss.tail.map f) (q' :: rest) (m + 1) := by
  cases ss with
  | nil => simp [sideChainK, hf]
  | cons s ss => rfl

variable (Cat ws Dt) in
/-- **One more port of the wraps**: from the regrouping of the wraps by the later ports, that of the wraps by all the
ports. -/
theorem deq_wraps_step (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) (hcups : CupsOK Cat ws Dt)
    (oR oL : Option (RotSide P)) (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (hAR : Cat.Listed (rotSideColours Cat oR)) (hAL : Cat.Listed (rotSideColours Cat oL))
    (ss : List (Option (RotSide P) × Option (RotSide P))) (q q' : ℕ × Bool) (rest : List (ℕ × Bool)) (m : ℕ)
    (Δ : Disc Letter (Piece P)) (kΔ : List PlusVarKey)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ)
    (hq : RotPortOK Cat ws Dt oR oL q) (hs : SeamOK Cat ws Dt oR oL kaR kiR kaL kiL (ss.headD (none, none)) m)
    (hrest : WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1))
    (kW : KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss.tail (q' :: rest) Δ).term
      (plusKinds Cat ws))) (wrapsK kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) ++ kΔ))
    (iW : ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss.tail
      (q' :: rest) Δ).term (plusKinds Cat ws))) = some (⟨u, v, x⟩, p) →
        u = lw (rotSideColours Cat oR ++ rotSideColours Cat oL))
    (dW : DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss.tail (q' :: rest) Δ).term
      (plusKinds Cat ws))) (wrapsK kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) ++ kΔ)
      (rotWrapsRegrouped Cat ws oR oL (ss.tail.map Prod.fst) (ss.tail.map Prod.snd) (q' :: rest)
        (flatten Cat ws (Δ.term (plusKinds Cat ws))))
      (sideChainK kaL kiL (ss.tail.map Prod.snd) (q' :: rest) (m + 1) ++
        sideChainK kaR kiR (ss.tail.map Prod.fst) (q' :: rest) (m + 1) ++ kΔ)) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss (q :: q' :: rest) Δ).term
      (plusKinds Cat ws))) (wrapsK kaR kiR kaL kiL ss (q :: q' :: rest) m ++ kΔ) ∧
    (∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss
      (q :: q' :: rest) Δ).term (plusKinds Cat ws))) = some (⟨u, v, x⟩, p) →
        u = lw (rotSideColours Cat oR ++ rotSideColours Cat oL)) ∧
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss (q :: q' :: rest) Δ).term
      (plusKinds Cat ws))) (wrapsK kaR kiR kaL kiL ss (q :: q' :: rest) m ++ kΔ)
      (rotWrapsRegrouped Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (q :: q' :: rest)
        (flatten Cat ws (Δ.term (plusKinds Cat ws))))
      (sideChainK kaL kiL (ss.map Prod.snd) (q :: q' :: rest) m ++
        sideChainK kaR kiR (ss.map Prod.fst) (q :: q' :: rest) m ++ kΔ) := by
  have hD : rotWraps' Cat ws oR oL ss (q :: q' :: rest) Δ = rotWrap Cat ws oR oL q (seamDisc Cat oR oL
      (ss.headD (none, none)) (rotWraps' Cat ws oR oL ss.tail (q' :: rest) Δ)) := rfl
  have hK : wrapsK kaR kiR kaL kiL ss (q :: q' :: rest) m = sideSeamK (kaL m) (kiL m) (ss.headD (none, none)).2 ++
      sideSeamK (kaR m) (kiR m) (ss.headD (none, none)).1 ++ wrapsK kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) := rfl
  rw [hD, hK, sideChainK_cons_map kaL kiL Prod.snd rfl, sideChainK_cons_map kaR kiR Prod.fst rfl]
  have hRHS : rotWrapsRegrouped Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (q :: q' :: rest)
      (flatten Cat ws (Δ.term (plusKinds Cat ws))) =
      stepRHS (flatten Cat ws (.ident (rotSideColours Cat oR ++ rotSideColours Cat oL)))
        (flatten Cat ws (.ident (rotSideColours Cat oR))) (flatten Cat ws (.ident (rotSideColours Cat oL)))
        (Cat.idPorts ws [q]) (.identity (q.1, !q.2)) (Cat.idPorts ws (q' :: rest)) (Cat.idPorts ws (q :: q' :: rest))
        (Cat.idPorts ws (dualPorts (q :: q' :: rest))) (.cup q) (flatten Cat ws (sideChi Cat ws q oL))
        (flatten Cat ws (sideChi Cat ws q oR)) (sideSeamE Cat ws (ss.headD (none, none)).2)
        (sideSeamE Cat ws (ss.headD (none, none)).1) (Cat.cupPorts ws (q' :: rest))
        (sideChainE Cat ws oL (ss.tail.map Prod.snd) (q' :: rest)) (sideChainE Cat ws oR (ss.tail.map Prod.fst) (q' :: rest))
        (flatten Cat ws (Δ.term (plusKinds Cat ws))) := by
    unfold rotWrapsRegrouped
    rw [sideChainE_cons_map oL Prod.snd rfl ss q q' rest, sideChainE_cons_map oR Prod.fst rfl ss q q' rest]
    rfl
  rw [hRHS]
  -- the side chains of the later ports
  obtain ⟨kCL, wCL, lCL, uCL⟩ := sideChainL_ok Cat ws Dt hP oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1)
    (List.cons_ne_nil _ _) hrest
  have kCR := sideChainR_kOk Cat ws Dt oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) (List.cons_ne_nil _ _) hrest
  -- the seam
  generalize hs0 : ss.headD (none, none) = sp at hs ⊢
  obtain ⟨sR, sL⟩ := sp
  obtain ⟨hsL, hsR, hLn, hRn, hsLC, hsUT, rsR, rsL⟩ := hs
  obtain ⟨hcup, hlq, wchiL, kchiL, wchiR, kchiR, -, -⟩ := hq
  obtain ⟨wcupX, kcupX, -, -⟩ := hcups (leafPorts Cat ws (Cat.pws ws [q]))
  obtain ⟨wcups, kcups, lcups, ucups⟩ := hcups (q' :: rest)
  -- units
  have hlA : Cat.Listed (rotSideColours Cat oR ++ rotSideColours Cat oL) := by simp [hAR, hAL]
  have hIA := unitOn_wrapI (Dt := Dt) Cat ws hlA
  have hIAR := unitOn_wrapI (Dt := Dt) Cat ws hAR
  have hIAL := unitOn_wrapI (Dt := Dt) Cat ws hAL
  have h0 := unitOn_wrapI (Dt := Dt) Cat ws (w := []) (by simp)
  have hIX := unitOn_wrapI (Dt := Dt) Cat ws hlq
  have hlXd : Cat.Listed (dualStr (plusKinds Cat ws) (Cat.pws ws [q])) := by
    rw [dualStr_eq]; exact listed_dual_of hlq
  have hIXd := unitOn_wrapI (Dt := Dt) Cat ws hlXd
  have hX' := unitOn_idPorts (Dt := Dt) Cat ws [q]
  have hXd' : UnitOn Dt P.X (Cat.plusProgram ws) (.identity (q.1, !q.2)) (lw (dualStr (plusKinds Cat ws)
      (Cat.pws ws [q]))) := by
    have := unitOn_identity (Dt := Dt) Cat ws (q.1, !q.2)
    rw [lw_dualStr_port]
    simpa [PlusCatalogue.pws] using this
  have hR := unitOn_idPorts (Dt := Dt) Cat ws (q' :: rest)
  have hRd := unitOn_idPorts (Dt := Dt) Cat ws (dualPorts (q' :: rest))
  have hQ : UnitOn Dt P.X (Cat.plusProgram ws) (Cat.idPorts ws (q :: q' :: rest))
      (lw (Cat.pws ws [q]) ++ lw (Cat.pws ws (q' :: rest))) := by
    have := unitOn_idPorts (Dt := Dt) Cat ws (q :: q' :: rest)
    rwa [lw_pws_cons] at this
  have hQd : UnitOn Dt P.X (Cat.plusProgram ws) (Cat.idPorts ws (dualPorts (q :: q' :: rest)))
      (lw (Cat.pws ws (dualPorts (q' :: rest))) ++ lw (dualStr (plusKinds Cat ws) (Cat.pws ws [q]))) := by
    have := unitOn_idPorts (Dt := Dt) Cat ws (dualPorts (q :: q' :: rest))
    rw [lw_dualStr_port]
    refine this.of_eq ?_
    simp [dualPorts, PlusCatalogue.pws]
  have hA' : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (rotSideColours Cat oR ++ rotSideColours Cat oL)))
      (lw (rotSideColours Cat oR) ++ lw (rotSideColours Cat oL)) := hIA.of_eq List.map_append
  -- the seams of the two sides
  have wsL := words_sideSeamE (Cat := Cat) (ws := ws) (s := sL) (fun sm h => (hsL sm h).2.2) hLn
  have wsR := words_sideSeamE (Cat := Cat) (ws := ws) (s := sR) (fun sm h => (hsR sm h).2.2) hRn
  have ksL := kOk_sideSeamE (Cat := Cat) (ws := ws) (ka := kaL m) (ki := kiL m) (s := sL)
    (fun sm h => ⟨(hsL sm h).1, (hsL sm h).2.1⟩)
  have ksR := kOk_sideSeamE (Cat := Cat) (ws := ws) (ka := kaR m) (ki := kiR m) (s := sR)
    (fun sm h => ⟨(hsR sm h).1, (hsR sm h).2.1⟩)
  have kcup : KOk P.X (Cat.plusProgram ws) (.cup q) [] := kOk_of_count rfl
  -- the seam with its local tensors, and the later ports regrouped
  set W := rotWraps' Cat ws oR oL ss.tail (q' :: rest) Δ with hWd
  have dS := deq_seamDisc (Dt := Dt) oR oL sR sL W (wrapsK kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) ++ kΔ)
    (kaR m) (kiR m) (kaL m) (kiL m) h0 hIAR hIAL kW hsL hsR hLn hRn (fun _ _ => iW)
  have kSEAM : KOk P.X (Cat.plusProgram ws) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR)))
      (sideSeamE Cat ws sL)) (.tensor (sideSeamE Cat ws sR) (flatten Cat ws (.ident (rotSideColours Cat oL)))))
      (sideSeamK (kaL m) (kiL m) sL ++ sideSeamK (kaR m) (kiR m) sR) :=
    (ksL.unit_tensor hIAR).comp (ksR.tensor_unit hIAL)
  have kRW : KOk P.X (Cat.plusProgram ws) (rotWrapsRegrouped Cat ws oR oL (ss.tail.map Prod.fst)
      (ss.tail.map Prod.snd) (q' :: rest) (flatten Cat ws (Δ.term (plusKinds Cat ws))))
      (sideChainK kaL kiL (ss.tail.map Prod.snd) (q' :: rest) (m + 1) ++
        sideChainK kaR kiR (ss.tail.map Prod.fst) (q' :: rest) (m + 1) ++ kΔ) :=
    KOk.of_eq ((kcups.unit_tensor hIA).comp ((((kCL.unit_tensor hIAR).comp (kCR.tensor_unit hIAL)).tensor_unit hRd).comp
      ((hΔ.tensor_unit hRd).unit_tensor hR))) (by simp)
  have dI := dS.trans (deq_comp (DEq.refl _ _) dW kSEAM kSEAM)
  have kI := kOk_seamDisc (Dt := Dt) oR oL sR sL W (wrapsK kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) ++ kΔ)
    (kaR m) (kiR m) (kaL m) (kiL m) kW ⟨_, hIAR⟩ ⟨_, hIAL⟩ (fun sm h => ⟨(hsL sm h).1, (hsL sm h).2.1⟩)
    (fun sm h => ⟨(hsR sm h).1, (hsR sm h).2.1⟩)
  -- the wrap
  have kchi : KOk P.X (Cat.plusProgram ws) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR)))
      (flatten Cat ws (sideChi Cat ws q oL))) (.tensor (flatten Cat ws (sideChi Cat ws q oR))
        (flatten Cat ws (.ident (rotSideColours Cat oL))))) [] :=
    (kchiL.unit_tensor hIAR).comp (kchiR.tensor_unit hIAL)
  have kA := kcupX.unit_tensor hIA
  have kB := kchi.tensor_unit hIXd
  refine ⟨?_, ?_, ?_⟩
  · exact KOk.of_eq (kA.comp (kB.comp ((kI.tensor_unit hIXd).unit_tensor hIX))) (by simp)
  · apply inWord_comp
    intro u v x p h
    have := (hIA.words.tensor wcupX) u v x p h
    rw [this.1, List.append_nil]
  · have dA := hcup.unit_tensor hIA
    have dC := DEq.unit_tensor hIX (DEq.tensor_unit hIXd dI kI (kSEAM.comp kRW))
    have dL := deq_comp dA (deq_comp (DEq.refl _ []) dC kB kB) kA (kcup.unit_tensor hIA)
    have dSt := deq_step hP h0 hA' hIAR hIAL hIX hIXd hX' hXd' hR hRd hQ hQd wchiL wchiR wsL wsR wcups wCL kcup
      kchiL kchiR ksL ksR kcups kCL kCR hΔ rsL rsR lcups ucups lCL uCL
    exact (dL.keys (by simp) (by simp)).trans (dSt.keys rfl (by simp))


variable (Cat ws Dt) in
/-- **The wraps with the seams agree with their regrouping** (Lemma 14.43, the disc of the map of a form): the cups of
all the ports, the left side crossing them with its seams, then the right side, then the disc inside. -/
theorem deq_rotWraps (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) (hcups : CupsOK Cat ws Dt)
    (oR oL : Option (RotSide P)) (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (hAR : Cat.Listed (rotSideColours Cat oR)) (hAL : Cat.Listed (rotSideColours Cat oL))
    (Δ : Disc Letter (Piece P)) (kΔ : List PlusVarKey)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), Q ≠ [] →
      WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss Q m →
      KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss Q Δ).term (plusKinds Cat ws)))
        (wrapsK kaR kiR kaL kiL ss Q m ++ kΔ) ∧
      (∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss Q Δ).term
        (plusKinds Cat ws))) = some (⟨u, v, x⟩, p) → u = lw (rotSideColours Cat oR ++ rotSideColours Cat oL)) ∧
      DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((rotWraps' Cat ws oR oL ss Q Δ).term (plusKinds Cat ws)))
        (wrapsK kaR kiR kaL kiL ss Q m ++ kΔ)
        (rotWrapsRegrouped Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) Q
          (flatten Cat ws (Δ.term (plusKinds Cat ws))))
        (sideChainK kaL kiL (ss.map Prod.snd) Q m ++ sideChainK kaR kiR (ss.map Prod.fst) Q m ++ kΔ)
  | _, [], _, h, _ => absurd rfl h
  | ss, [q], m, _, h => by
      obtain ⟨k, i, dd⟩ := deq_wraps_one Cat ws Dt hcups oR oL hAR hAL q h Δ kΔ hΔ (ss.map Prod.fst) (ss.map Prod.snd)
      exact ⟨k, i, dd.keys rfl (by simp [sideChainK])⟩
  | ss, q :: q' :: rest, m, _, h => by
      obtain ⟨hq, hs, hrest⟩ := h
      obtain ⟨kW, iW, dW⟩ := deq_rotWraps hP hcups oR oL kaR kiR kaL kiL hAR hAL Δ kΔ hΔ ss.tail (q' :: rest) (m + 1)
        (List.cons_ne_nil _ _) hrest
      exact deq_wraps_step Cat ws Dt hP hcups oR oL kaR kiR kaL kiL hAR hAL ss q q' rest m Δ kΔ hΔ hq hs hrest kW iW dW

end SymPlGH.Paper.Section14Composite
