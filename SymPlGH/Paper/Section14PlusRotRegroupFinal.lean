module

public import SymPlGH.Paper.Section14PlusRotRegroupOuter

/-!
# The regrouping of the disc of the map of a rotated form (proof of Lemma 14.36, with Lemma 14.43)

The local tensors (C1) of the inclusions and of the adjoints of the inclusions of the two sides are parts beside the
colour wires (`deq_inclR`, `deq_inclL`, `deq_adjL`, `deq_adjR`; an identity side contributes a unit), a side of the
regrouped disc is its inclusion, the side crossing the ports, then its adjoint (`deq_rotSideRegrouped`), and the disc
with the seams agrees with its regrouping (`deq_rotDisc_regrouped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}

/-- The inclusion of a side; the identity of the empty word for an identity side. -/
def sideInclE : Option (RotSide P) → CExpr P.R.signature
  | none => flatten Cat ws (.ident [])
  | some sp => sp.incl.expr

/-- The adjoint of the inclusion of a side; the identity of the empty word for an identity side. -/
def sideAdjE : Option (RotSide P) → CExpr P.R.signature
  | none => flatten Cat ws (.ident [])
  | some sp => sp.adj.expr

/-- Keys present only for a side that is a map. -/
def optK (k : List PlusVarKey) : Option (RotSide P) → List PlusVarKey
  | none => []
  | some _ => k

variable {Cat ws}

/-- The words of the expansion of an expression start at a given word. -/
def InWord (c : CExpr P.R.signature) (U : List (Fin P.R.letters)) : Prop :=
  ∀ u v x p, CExpr.expandVars P.X (Cat.plusProgram ws) c = some (⟨u, v, x⟩, p) → u = U

/-- A unit on the input word of an expression composed before it. -/
theorem deq_insert_unit {U c : CExpr P.R.signature} {w : List (Fin P.R.letters)} {k : List PlusVarKey}
    (hU : UnitOn Dt P.X (Cat.plusProgram ws) U w) (hin : InWord (Cat := Cat) (ws := ws) c w) :
    DEq Dt P.X (Cat.plusProgram ws) c k (.comp U c) k :=
  (deq_comp_unit_left (Dt := Dt) U c k (fun u v x p h => by rw [hin u v x p h]; exact hU)).symm

/-- **The inclusion of the right side (C1)** beside the wire of the left side. -/
theorem deq_inclR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hI : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [])
    (hS : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (sideSrc oL))) (lw (sideSrc oL)))
    (hk : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.incl.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ)
    (hin : oR = none → InWord (Cat := Cat) (ws := ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) (lw (sideSrc oL))) :
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((inclR oR oL Δ).term (plusKinds Cat ws))) (optK k oR ++ kΔ)
      (.comp (.tensor (sideInclE Cat ws oR) (flatten Cat ws (.ident (sideSrc oL))))
        (flatten Cat ws (Δ.term (plusKinds Cat ws)))) (optK k oR ++ kΔ) := by
  rcases oR with _ | r
  · exact deq_insert_unit (hI.tensor hS) (hin rfl)
  · exact deq_local_nil (Dt := Dt) hI ((hk r rfl).tensor_unit hS) hΔ

/-- **The inclusion of the left side (C1)** beside the colour wires of the right side. -/
theorem deq_inclL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hI : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [])
    (hA : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (rotSideColours Cat oR))) (lw (rotSideColours Cat oR)))
    (hk : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.incl.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ)
    (hin : oL = none → InWord (Cat := Cat) (ws := ws) (flatten Cat ws (Δ.term (plusKinds Cat ws)))
      (lw (rotSideColours Cat oR) ++ [])) :
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((inclL Cat oR oL Δ).term (plusKinds Cat ws))) (optK k oL ++ kΔ)
      (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideInclE Cat ws oL))
        (flatten Cat ws (Δ.term (plusKinds Cat ws)))) (optK k oL ++ kΔ) := by
  rcases oL with _ | l
  · exact deq_insert_unit (hA.tensor hI) (hin rfl)
  · exact deq_local_nil (Dt := Dt) hI ((hk l rfl).unit_tensor hA) hΔ

/-- **The adjoint of the inclusion of the left side (C1)** beside the colour wires of the right side. -/
theorem deq_adjL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hI : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [])
    (hA : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (rotSideColours Cat oR))) (lw (rotSideColours Cat oR)))
    (hk : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.adj.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ)
    (hin : oL = none → InWord (Cat := Cat) (ws := ws) (flatten Cat ws (Δ.term (plusKinds Cat ws)))
      (lw (rotSideColours Cat oR) ++ [])) :
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((adjL Cat oR oL Δ).term (plusKinds Cat ws))) (optK k oL ++ kΔ)
      (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideAdjE Cat ws oL))
        (flatten Cat ws (Δ.term (plusKinds Cat ws)))) (optK k oL ++ kΔ) := by
  rcases oL with _ | l
  · exact deq_insert_unit (hA.tensor hI) (hin rfl)
  · exact deq_local_nil (Dt := Dt) hI ((hk l rfl).unit_tensor hA) hΔ

/-- **The adjoint of the inclusion of the right side (C1)** beside the wire of the target of the left side. -/
theorem deq_adjR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hI : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident [])) [])
    (hT : UnitOn Dt P.X (Cat.plusProgram ws) (flatten Cat ws (.ident (sideTgt oL))) (lw (sideTgt oL)))
    (hk : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.adj.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ)
    (hin : oR = none → InWord (Cat := Cat) (ws := ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) (lw (sideTgt oL))) :
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((adjR Cat oR oL Δ).term (plusKinds Cat ws))) (optK k oR ++ kΔ)
      (.comp (.tensor (sideAdjE Cat ws oR) (flatten Cat ws (.ident (sideTgt oL))))
        (flatten Cat ws (Δ.term (plusKinds Cat ws)))) (optK k oR ++ kΔ) := by
  rcases oR with _ | r
  · exact deq_insert_unit (hI.tensor hT) (hin rfl)
  · exact deq_local_nil (Dt := Dt) hI ((hk r rfl).tensor_unit hT) hΔ

/-- The keys of an identity side crossing the ports: none. -/
theorem sideChainK_none (ka ki : ℕ → List PlusVarKey) :
    ∀ (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), (∀ x ∈ ss, x = none) →
      sideChainK ka ki ss Q m = []
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | ss, _ :: q' :: rest, m, h => by
      have ht : ∀ x ∈ ss.tail, x = none := fun x hx => h x (List.mem_of_mem_tail hx)
      have hh : ss.headD none = none := by
        cases ss with
        | nil => rfl
        | cons x ss => exact h x (by simp)
      simp only [sideChainK, hh, sideSeamK, sideChainK_none ka ki ss.tail (q' :: rest) (m + 1) ht, List.append_nil]

/-- **An identity side crossing the ports is a unit.** -/
theorem unitOn_sideChainE_none :
    ∀ (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool)), Q ≠ [] → (∀ x ∈ ss, x = none) →
      (∀ q ∈ Q, Cat.Listed (Cat.pws ws [q])) →
      UnitOn Dt P.X (Cat.plusProgram ws) (sideChainE Cat ws none ss Q) (lw (Cat.pws ws Q))
  | _, [], h, _, _ => absurd rfl h
  | _, [q], _, _, hl => unitOn_wrapI Cat ws (hl q (by simp))
  | ss, q :: q' :: rest, _, h, hl => by
      have ht : ∀ x ∈ ss.tail, x = none := fun x hx => h x (List.mem_of_mem_tail hx)
      have hh : ss.headD none = none := by
        cases ss with
        | nil => rfl
        | cons x ss => exact h x (by simp)
      have ih := unitOn_sideChainE_none ss.tail (q' :: rest) (List.cons_ne_nil _ _) ht
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hχ := unitOn_wrapI (Dt := Dt) Cat ws (hl q (by simp))
      have hIr := unitOn_idPorts (Dt := Dt) Cat ws (q' :: rest)
      have hIq := unitOn_idPorts (Dt := Dt) Cat ws [q]
      have h0 := unitOn_wrapI (Dt := Dt) Cat ws (w := []) (by simp)
      simp only [sideChainE, hh]
      have u1 := hχ.tensor hIr
      have u2 := hIq.tensor (UnitOn.comp' Cat ws (h0.tensor hIr) ih)
      rw [lw_pws_cons]
      exact UnitOn.comp' Cat ws u1 u2

variable (Cat ws Dt) in
/-- **A side of the regrouped disc** agrees with its inclusion beside the ports, the side crossing the ports, then the
ports beside its adjoint. -/
theorem deq_rotSideRegrouped (c₁ : List Item) (o : Option (RotSide P)) (ss : List (Option (RotSide P)))
    (ka ki : ℕ → List PlusVarKey) (m : ℕ) (kIn kAd : List PlusVarKey)
    (hS : ∀ sp, o = some sp → ChainSeams ss (rotPorts Cat ws c₁) ∧
      ChainSeamKeys Cat ws ka ki ss (rotPorts Cat ws c₁) m ∧ KOk P.X (Cat.plusProgram ws) sp.incl.expr kIn ∧
        KOk P.X (Cat.plusProgram ws) sp.adj.expr kAd)
    (hN : o = none → (∀ x ∈ ss, x = none) ∧ (∀ q ∈ rotPorts Cat ws c₁, Cat.Listed (Cat.pws ws [q])) ∧
      lw (P := P) (Cat.pws ws (dualPorts (Cat.ports ws c₁))) = lw (Cat.pws ws (rotPorts Cat ws c₁))) :
    DEq Dt P.X (Cat.plusProgram ws) (rotSideRegrouped Cat ws c₁ o ss)
      (optK kIn o ++ sideChainK ka ki ss (rotPorts Cat ws c₁) m ++ optK kAd o)
      (.comp (.tensor (sideInclE Cat ws o) (Cat.idPorts ws (rotPorts Cat ws c₁)))
        (.comp (sideChainE Cat ws o ss (rotPorts Cat ws c₁))
          (.tensor (Cat.idPorts ws (rotPorts Cat ws c₁)) (sideAdjE Cat ws o))))
      (optK kIn o ++ sideChainK ka ki ss (rotPorts Cat ws c₁) m ++ optK kAd o) := by
  rcases o with _ | sp
  · obtain ⟨hss, hl, hw⟩ := hN rfl
    have hIQ := unitOn_idPorts (Dt := Dt) Cat ws (rotPorts Cat ws c₁)
    have h0 := unitOn_wrapI (Dt := Dt) Cat ws (w := []) (by simp)
    have hC := unitOn_sideChainE_none (Dt := Dt) ss _ (rotPorts_ne_nil Cat ws c₁) hss hl
    have hU := UnitOn.comp' Cat ws (h0.tensor hIQ) (UnitOn.comp' Cat ws hC (hIQ.tensor h0 |>.of_eq (List.append_nil _)))
    have hL := (unitOn_idPorts (Dt := Dt) Cat ws (dualPorts (Cat.ports ws c₁))).of_eq hw
    rw [sideChainK_none ka ki ss _ m hss]
    exact deq_unit hL hU
  · obtain ⟨hcs, hck, hki, hka⟩ := hS sp rfl
    exact deq_rotChainE Cat ws Dt sp ka ki sp.incl sp.adj kIn kAd ss _ m (rotPorts_ne_nil Cat ws c₁) hcs hck hki hka

variable (Cat ws Dt) in
/-- **The right side crossing the ports**: its words, and it is right-linear. -/
theorem sideChainR_ok (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) (oR oL : Option (RotSide P))
    (kaR kiR kaL kiL : ℕ → List PlusVarKey) :
    ∀ (ss : List (Option (RotSide P) × Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), Q ≠ [] →
      WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss Q m →
      Words P.X (Cat.plusProgram ws) (sideChainE Cat ws oR (ss.map Prod.fst) Q)
          (lw (rotSideColours Cat oR) ++ lw (Cat.pws ws Q)) (lw (Cat.pws ws Q) ++ lw (rotSideColours Cat oR)) ∧
        RLc Dt P.X (Cat.plusProgram ws) (sideChainE Cat ws oR (ss.map Prod.fst) Q)
          (sideChainK kaR kiR (ss.map Prod.fst) Q m)
  | _, [], _, h, _ => absurd rfl h
  | _, [q], _, _, h => by
      obtain ⟨-, -, -, -, hw, -, -, -⟩ := h
      exact ⟨hw, rLc_nil _⟩
  | ss, q :: q' :: rest, m, _, h => by
      obtain ⟨hq, hs, hrest⟩ := h
      obtain ⟨-, -, -, -, hw, hk, -, -⟩ := hq
      obtain ⟨-, hsR, -, hRn, -, -, hsRL, -⟩ := hs
      obtain ⟨ihw, ihr⟩ := sideChainR_ok hP oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) (List.cons_ne_nil _ _) hrest
      have ihk := sideChainR_kOk Cat ws Dt oR oL kaR kiR kaL kiL ss.tail (q' :: rest) (m + 1) (List.cons_ne_nil _ _) hrest
      have hIr := unitOn_idPorts (Dt := Dt) Cat ws (q' :: rest)
      have hIq := unitOn_idPorts (Dt := Dt) Cat ws [q]
      have hsw := words_sideSeamE (Cat := Cat) (ws := ws) (fun sm h => (hsR sm h).2.2) hRn
      have hsk := kOk_sideSeamE (Cat := Cat) (ws := ws) (ka := kaR m) (ki := kiR m)
        (fun sm h => ⟨(hsR sm h).1, (hsR sm h).2.1⟩)
      rw [List.map_tail] at ihw ihr ihk
      simp only [sideChainE, sideChainK, headD_map_fst]
      refine ⟨?_, ?_⟩
      · have w1 := hw.tensor hIr.words
        have w2 := hIq.words.tensor ((hsw.tensor hIr.words).comp ihw)
        refine Words.of_eq (w1.comp (Words.of_eq w2 (by simp) rfl)) ?_ ?_
        · simp [PlusCatalogue.pws]
        · simp [PlusCatalogue.pws]
      · have r1 := RLc.tensor hP (rLc_nil (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) _)
          (rLc_nil (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.idPorts ws (q' :: rest))) hk
        have r2 := RLc.comp (RLc.tensor hP hsRL (rLc_nil (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws)
          (Cat.idPorts ws (q' :: rest))) hsk) ihr (KOk.tensor hsk hIr.kOk)
        have r3 := RLc.tensor hP (rLc_nil (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.idPorts ws [q])) r2
          hIq.kOk
        exact RLc.of_eq (RLc.comp r1 r3 (KOk.tensor hk hIr.kOk)) (by simp)

theorem kOk_ident (w : Word) : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (.ident w)) [] :=
  kOk_of_count (by simp [flatten, plusVarCount_idPorts])

theorem kOk_inclR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hk : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.incl.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((inclR oR oL Δ).term (plusKinds Cat ws))) (optK k oR ++ kΔ) := by
  rcases oR with _ | r
  · exact hΔ
  · exact KOk.of_eq ((KOk.tensor (hk r rfl) (kOk_ident _)).comp (KOk.tensor hΔ (kOk_ident []))) (by simp [optK])

theorem kOk_inclL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hk : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.incl.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((inclL Cat oR oL Δ).term (plusKinds Cat ws))) (optK k oL ++ kΔ) := by
  rcases oL with _ | l
  · exact hΔ
  · exact KOk.of_eq ((KOk.tensor (kOk_ident _) (hk l rfl)).comp (KOk.tensor hΔ (kOk_ident []))) (by simp [optK])

theorem kOk_adjL (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hk : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.adj.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((adjL Cat oR oL Δ).term (plusKinds Cat ws))) (optK k oL ++ kΔ) := by
  rcases oL with _ | l
  · exact hΔ
  · exact KOk.of_eq ((KOk.tensor (kOk_ident _) (hk l rfl)).comp (KOk.tensor hΔ (kOk_ident []))) (by simp [optK])

theorem kOk_adjR (oR oL : Option (RotSide P)) (Δ : Disc Letter (Piece P)) (k kΔ : List PlusVarKey)
    (hk : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.adj.expr k)
    (hΔ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (Δ.term (plusKinds Cat ws))) kΔ) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws ((adjR Cat oR oL Δ).term (plusKinds Cat ws))) (optK k oR ++ kΔ) := by
  rcases oR with _ | r
  · exact hΔ
  · exact KOk.of_eq ((KOk.tensor (hk r rfl) (kOk_ident _)).comp (KOk.tensor hΔ (kOk_ident []))) (by simp [optK])

/-- The keys of the chain of a side fit it. -/
theorem kOk_rotChainE (sp : RotSide P) (ka ki : ℕ → List PlusVarKey) :
    ∀ (incl adj : Piece P) (kIn kAd : List PlusVarKey) (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ),
      Q ≠ [] → ChainSeams ss Q → ChainSeamKeys Cat ws ka ki ss Q m →
      KOk P.X (Cat.plusProgram ws) incl.expr kIn → KOk P.X (Cat.plusProgram ws) adj.expr kAd →
      KOk P.X (Cat.plusProgram ws) (rotChainE Cat ws sp.side incl ss adj Q) (kIn ++ sideChainK ka ki ss Q m ++ kAd)
  | _, _, _, _, _, [], _, h, _, _, _, _ => absurd rfl h
  | incl, adj, kIn, kAd, ss, [q], m, _, _, _, hI, hA => by
      have hR : rotChainE Cat ws sp.side incl ss adj [q] = rotBlockE Cat ws sp.side incl adj q := by
        rcases ss with _ | ⟨_ | _, _⟩ <;> rfl
      rw [hR]
      exact KOk.of_eq ((KOk.tensor hI (kOk_idPorts [q])).comp ((kOk_crossChi sp.side q).comp
        ((kOk_crossDualChi sp.side q).comp (KOk.tensor (kOk_idPorts [q]) hA)))) (by simp [sideChainK])
  | incl, adj, kIn, kAd, ss, q :: q' :: rest, m, _, hS, hK, hI, hA => by
      obtain ⟨⟨sm, hsm⟩, hS'⟩ := hS
      obtain ⟨hK1, hK'⟩ := hK
      obtain ⟨ksa, ksi⟩ := hK1 sm hsm
      obtain ⟨ss0, rfl⟩ : ∃ ss0, ss = some sm :: ss0 := by
        cases ss with
        | nil => simp at hsm
        | cons x ss0 => simp at hsm; exact ⟨ss0, by rw [hsm]⟩
      have ih := kOk_rotChainE sp ka ki sm.incl adj (ki m) kAd ss0 (q' :: rest) (m + 1) (List.cons_ne_nil _ _) hS' hK'
        ksi hA
      have kB := (KOk.tensor hI (kOk_idPorts [q])).comp ((kOk_crossChi sp.side q).comp
        ((kOk_crossDualChi sp.side q).comp (KOk.tensor (kOk_idPorts [q]) ksa)))
      exact KOk.of_eq ((KOk.tensor kB (kOk_idPorts (q' :: rest))).comp (KOk.tensor (kOk_idPorts [q]) ih))
        (by simp [sideChainK, sideSeamK])

variable (Cat ws Dt) in
/-- **The disc with the seams, its wraps regrouped**: the inclusions of the two sides, the regrouped wraps round the
adjoints of the inclusions and the disc of the map, then the pairing. -/
theorem deq_rotDisc_lhs (hP : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)) (hcups : CupsOK Cat ws Dt)
    (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ c₂ : List Item)
    (dJ : Disc Letter (Piece P)) (kRi kLi kLa kRa kJ : List PlusVarKey) (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (hW : WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1)
    (hAR : Cat.Listed (rotSideColours Cat oR)) (hAL : Cat.Listed (rotSideColours Cat oL)) (hSL : Cat.Listed (sideSrc oL))
    (hTL : Cat.Listed (sideTgt oL))
    (hkRi : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.incl.expr kRi)
    (hkLi : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.incl.expr kLi)
    (hkLa : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.adj.expr kLa)
    (hkRa : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.adj.expr kRa)
    (hkJ : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (dJ.term (plusKinds Cat ws))) kJ)
    (winL : ∀ l, oL = some l → InWord (Cat := Cat) (ws := ws) l.incl.expr (lw l.incl.src))
    (wadR : ∀ r, oR = some r → InWord (Cat := Cat) (ws := ws) r.adj.expr (lw (rotSideColours Cat oR)))
    (hJin : InWord (Cat := Cat) (ws := ws) (flatten Cat ws (dJ.term (plusKinds Cat ws))) (lw (sideTgt oR ++ sideTgt oL))) :
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((rotDisc' Cat ws oR oL ss c₁ c₂ dJ).term (plusKinds Cat ws))) (optK kRi oR ++ optK kLi oL ++ wrapsK kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 ++ optK kLa oL ++ optK kRa oR ++ kJ)
      (.comp (.comp (.tensor (sideInclE Cat ws oR) (flatten Cat ws (.ident (sideSrc oL)))) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideInclE Cat ws oL)) (rotWrapsRegrouped Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (rotPorts Cat ws c₁) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideAdjE Cat ws oL)) (.comp (.tensor (sideAdjE Cat ws oR) (flatten Cat ws (.ident (sideTgt oL)))) (flatten Cat ws (dJ.term (plusKinds Cat ws)))))))) (.tensor (flatten Cat ws (.ident [])) (.tensor (Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁)))) (flatten Cat ws (.ident (Cat.pws ws (Cat.ports ws c₂) ++ Cat.pws ws (Cat.ports ws c₁))))))) (optK kRi oR ++ optK kLi oL ++ sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ optK kLa oL ++ optK kRa oR ++ kJ) := by
  have hQne := rotPorts_ne_nil Cat ws c₁
  have hI0 := unitOn_wrapI (Dt := Dt) Cat ws (w := []) (by simp)
  have hIAR := unitOn_wrapI (Dt := Dt) Cat ws hAR
  have hIAL := unitOn_wrapI (Dt := Dt) Cat ws hAL
  have hISL := unitOn_wrapI (Dt := Dt) Cat ws hSL
  have hITL := unitOn_wrapI (Dt := Dt) Cat ws hTL
  have hlA : Cat.Listed ((rotSideColours Cat oR) ++ (rotSideColours Cat oL)) := by simp [hAR, hAL]
  have hIA := unitOn_wrapI (Dt := Dt) Cat ws hlA
  have hIQ := unitOn_idPorts (Dt := Dt) Cat ws (rotPorts Cat ws c₁)
  have hIQd := unitOn_idPorts (Dt := Dt) Cat ws (dualPorts (rotPorts Cat ws c₁))
  -- the inside: the adjoints and the disc of the map
  set Δ₁ := adjR Cat oR oL dJ with hΔ₁
  set Δ₀ := adjL Cat oR oL Δ₁ with hΔ₀
  have kΔ₁ := kOk_adjR oR oL dJ kRa kJ hkRa hkJ
  have kΔ₀ := kOk_adjL oR oL Δ₁ kLa (optK kRa oR ++ kJ) hkLa kΔ₁
  have dΔ₁ := deq_adjR (Dt := Dt) oR oL dJ kRa kJ hI0 hITL hkRa hkJ (by
    intro h; subst h; intro u v x p hx; rw [hJin u v x p hx]; rfl)
  have dΔ₀ := deq_adjL (Dt := Dt) oR oL Δ₁ kLa (optK kRa oR ++ kJ) hI0 hIAR hkLa kΔ₁ (by
    intro h; subst h
    rcases oR with _ | r
    · intro u v x p hx; rw [hJin u v x p hx]; rfl
    · apply inWord_comp
      intro u v x p hx
      obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, rfl, rfl, e1, e2, -, -⟩ := expandVars_tensor_split hx
      rw [wadR r rfl _ _ _ _ e1, (hITL.words _ _ _ _ e2).1]
      rfl)
  have kAdL : KOk P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideAdjE Cat ws oL)) (optK kLa oL) := by
    rcases oL with _ | l
    · exact (kOk_ident []).unit_tensor hIAR
    · exact (hkLa l rfl).unit_tensor hIAR
  have kAdR : KOk P.X (Cat.plusProgram ws) (.tensor (sideAdjE Cat ws oR) (flatten Cat ws (.ident (sideTgt oL)))) (optK kRa oR) := by
    rcases oR with _ | r
    · exact (kOk_ident []).tensor_unit hITL
    · exact (hkRa r rfl).tensor_unit hITL
  have kINNER : KOk P.X (Cat.plusProgram ws) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideAdjE Cat ws oL)) (.comp (.tensor (sideAdjE Cat ws oR) (flatten Cat ws (.ident (sideTgt oL)))) (flatten Cat ws (dJ.term (plusKinds Cat ws))))) (optK kLa oL ++ (optK kRa oR ++ kJ)) := kAdL.comp (kAdR.comp hkJ)
  have dIN := dΔ₀.trans (deq_comp (DEq.refl _ _) dΔ₁ kAdL kAdL)
  -- the wraps
  obtain ⟨kWt, iWt, dWt⟩ := deq_rotWraps Cat ws Dt hP hcups oR oL kaR kiR kaL kiL hAR hAL Δ₀
    (optK kLa oL ++ (optK kRa oR ++ kJ)) kΔ₀ ss (rotPorts Cat ws c₁) 1 hQne hW
  obtain ⟨kCL', -, -, -⟩ := sideChainL_ok Cat ws Dt hP oR oL kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 hQne hW
  have kCR' := sideChainR_kOk Cat ws Dt oR oL kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 hQne hW
  obtain ⟨-, kcups, -, -⟩ := hcups (rotPorts Cat ws c₁)
  have kA : KOk P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR ++ rotSideColours Cat oL))) (Cat.cupPorts ws (rotPorts Cat ws c₁))) [] :=
    kcups.unit_tensor hIA
  have kCHI := ((kCL'.unit_tensor hIAR).comp (kCR'.tensor_unit hIAL)).tensor_unit hIQd
  have dRW : DEq Dt P.X (Cat.plusProgram ws)
      (rotWrapsRegrouped Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (rotPorts Cat ws c₁) (flatten Cat ws (Δ₀.term (plusKinds Cat ws))))
      (sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ (optK kLa oL ++ (optK kRa oR ++ kJ)))
      (rotWrapsRegrouped Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (rotPorts Cat ws c₁) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideAdjE Cat ws oL)) (.comp (.tensor (sideAdjE Cat ws oR) (flatten Cat ws (.ident (sideTgt oL)))) (flatten Cat ws (dJ.term (plusKinds Cat ws))))))
      (sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ (optK kLa oL ++ (optK kRa oR ++ kJ))) :=
    (deq_comp (DEq.refl _ []) (deq_comp (DEq.refl _ _) (DEq.unit_tensor hIQ (DEq.tensor_unit hIQd dIN kΔ₀
      kINNER)) kCHI kCHI) kA kA).keys (by simp) (by simp)
  -- the inclusions
  set W := rotWraps' Cat ws oR oL ss (rotPorts Cat ws c₁) Δ₀ with hWd
  have dA2 := deq_inclL (Dt := Dt) oR oL W kLi (wrapsK kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 ++ (optK kLa oL ++ (optK kRa oR ++ kJ))) hI0 hIAR hkLi kWt (by
    intro h; subst h; intro u v x p hx; rw [iWt u v x p hx]; simp [rotSideColours])
  have kX1 := kOk_inclL oR oL W kLi (wrapsK kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 ++ (optK kLa oL ++ (optK kRa oR ++ kJ))) hkLi kWt
  have dA1 := deq_inclR (Dt := Dt) oR oL (inclL Cat oR oL W) kRi (optK kLi oL ++ (wrapsK kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 ++ (optK kLa oL ++ (optK kRa oR ++ kJ)))) hI0 hISL hkRi kX1 (by
    intro h; subst h
    rcases oL with _ | l
    · intro u v x p hx; rw [iWt u v x p hx]; rfl
    · apply inWord_comp
      intro u v x p hx
      obtain ⟨u₁, v₁, u₂, v₂, x₁, x₂, p₁, p₂, rfl, rfl, e1, e2, -, -⟩ := expandVars_tensor_split hx
      rw [(hIAR.words _ _ _ _ e1).1, winL l rfl _ _ _ _ e2]
      rfl)
  have kInR : KOk P.X (Cat.plusProgram ws) (.tensor (sideInclE Cat ws oR) (flatten Cat ws (.ident (sideSrc oL)))) (optK kRi oR) := by
    rcases oR with _ | r
    · exact (kOk_ident []).tensor_unit hISL
    · exact (hkRi r rfl).tensor_unit hISL
  have kInL : KOk P.X (Cat.plusProgram ws) (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideInclE Cat ws oL)) (optK kLi oL) := by
    rcases oL with _ | l
    · exact (kOk_ident []).unit_tensor hIAR
    · exact (hkLi l rfl).unit_tensor hIAR
  have E2 := deq_comp (DEq.refl _ _) dA2 kInR kInR
  have E3 := deq_comp (DEq.refl _ _) (deq_comp (DEq.refl _ _) dWt kInL kInL) kInR kInR
  have E4 := deq_comp (DEq.refl _ _) (deq_comp (DEq.refl _ _) dRW kInL kInL) kInR kInR
  have kRW : KOk P.X (Cat.plusProgram ws) (rotWrapsRegrouped Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (rotPorts Cat ws c₁) (.comp (.tensor (flatten Cat ws (.ident (rotSideColours Cat oR))) (sideAdjE Cat ws oL)) (.comp (.tensor (sideAdjE Cat ws oR) (flatten Cat ws (.ident (sideTgt oL)))) (flatten Cat ws (dJ.term (plusKinds Cat ws)))))) (sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ (optK kLa oL ++ (optK kRa oR ++ kJ))) :=
    KOk.of_eq (kA.comp (kCHI.comp ((kINNER.tensor_unit hIQd).unit_tensor hIQ))) (by simp)
  have kF := kOk_inclR oR oL (inclL Cat oR oL W) kRi (optK kLi oL ++ (wrapsK kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 ++ (optK kLa oL ++ (optK kRa oR ++ kJ)))) hkRi kX1
  have EF := ((dA1.trans E2).trans E3).trans E4
  have EP := deq_comp EF (DEq.refl (.tensor (flatten Cat ws (.ident [])) (.tensor (Cat.capPorts ws (leafPorts Cat ws
    (Cat.pws ws (Cat.ports ws c₁)))) (flatten Cat ws (.ident (Cat.pws ws (Cat.ports ws c₂) ++
      Cat.pws ws (Cat.ports ws c₁)))))) []) kF (kInR.comp (kInL.comp kRW))
  exact EP.keys (by simp) (by simp)

variable (Cat ws Dt) in
theorem kOk_rotSideRegrouped (c₁ : List Item) (o : Option (RotSide P)) (ss : List (Option (RotSide P)))
    (ka ki : ℕ → List PlusVarKey) (m : ℕ) (kIn kAd : List PlusVarKey)
    (hS : ∀ sp, o = some sp → ChainSeams ss (rotPorts Cat ws c₁) ∧
      ChainSeamKeys Cat ws ka ki ss (rotPorts Cat ws c₁) m ∧ KOk P.X (Cat.plusProgram ws) sp.incl.expr kIn ∧
        KOk P.X (Cat.plusProgram ws) sp.adj.expr kAd)
    (hN : o = none → ∀ x ∈ ss, x = none) :
    KOk P.X (Cat.plusProgram ws) (rotSideRegrouped Cat ws c₁ o ss)
      (optK kIn o ++ sideChainK ka ki ss (rotPorts Cat ws c₁) m ++ optK kAd o) := by
  rcases o with _ | sp
  · rw [sideChainK_none ka ki ss _ m (hN rfl)]
    exact kOk_idPorts _
  · obtain ⟨hcs, hck, hki, hka⟩ := hS sp rfl
    exact kOk_rotChainE sp ka ki sp.incl sp.adj kIn kAd ss _ m (rotPorts_ne_nil Cat ws c₁) hcs hck hki hka

variable (Cat ws Dt) in
/-- **The regrouped disc with its sides written out**: each side its inclusion, the side crossing the ports, then its
adjoint. -/
theorem deq_rotRegroupedE_rhs (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (cR cL cLt : List Item × List Item) (dJ : Disc Letter (Piece P))
    (kRi kLi kLa kRa kJ : List PlusVarKey) (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (hSL : ∀ sp, oL = some sp → ChainSeams (ss.map Prod.snd) (rotPorts Cat ws c₁) ∧
      ChainSeamKeys Cat ws kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ∧ KOk P.X (Cat.plusProgram ws) sp.incl.expr kLi ∧
        KOk P.X (Cat.plusProgram ws) sp.adj.expr kLa)
    (hNL : oL = none → (∀ x ∈ ss.map Prod.snd, x = none) ∧ (∀ q ∈ (rotPorts Cat ws c₁), Cat.Listed (Cat.pws ws [q])) ∧
      lw (P := P) (Cat.pws ws (dualPorts (Cat.ports ws c₁))) = lw (Cat.pws ws (rotPorts Cat ws c₁)))
    (hSR : ∀ sp, oR = some sp → ChainSeams (ss.map Prod.fst) (rotPorts Cat ws c₁) ∧
      ChainSeamKeys Cat ws kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ∧ KOk P.X (Cat.plusProgram ws) sp.incl.expr kRi ∧
        KOk P.X (Cat.plusProgram ws) sp.adj.expr kRa)
    (hNR : oR = none → (∀ x ∈ ss.map Prod.fst, x = none) ∧ (∀ q ∈ (rotPorts Cat ws c₁), Cat.Listed (Cat.pws ws [q])) ∧
      lw (P := P) (Cat.pws ws (dualPorts (Cat.ports ws c₁))) = lw (Cat.pws ws (rotPorts Cat ws c₁)))
    (hkSL : KOk P.X (Cat.plusProgram ws) (.comp (.tensor (sideInclE Cat ws oL) (Cat.idPorts ws (rotPorts Cat ws c₁))) (.comp (sideChainE Cat ws oL (ss.map Prod.snd) (rotPorts Cat ws c₁)) (.tensor (Cat.idPorts ws (rotPorts Cat ws c₁)) (sideAdjE Cat ws oL)))) (optK kLi oL ++ sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ optK kLa oL)) (hkSR : KOk P.X (Cat.plusProgram ws) (.comp (.tensor (sideInclE Cat ws oR) (Cat.idPorts ws (rotPorts Cat ws c₁))) (.comp (sideChainE Cat ws oR (ss.map Prod.fst) (rotPorts Cat ws c₁)) (.tensor (Cat.idPorts ws (rotPorts Cat ws c₁)) (sideAdjE Cat ws oR)))) (optK kRi oR ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ optK kRa oR)) :
    DEq Dt P.X (Cat.plusProgram ws)
      (rotRegroupedE Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (c₁, c₂) cR cL cLt (flatten Cat ws (dJ.term (plusKinds Cat ws))))
      ((optK kLi oL ++ sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ optK kLa oL) ++ (optK kRi oR ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ optK kRa oR) ++ kJ) (.comp (.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))) (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁)))) (.comp (.tensor (.comp (.tensor (Cat.idPorts ws (Cat.ports ws cR.1)) (.comp (.tensor (sideInclE Cat ws oL) (Cat.idPorts ws (rotPorts Cat ws c₁))) (.comp (sideChainE Cat ws oL (ss.map Prod.snd) (rotPorts Cat ws c₁)) (.tensor (Cat.idPorts ws (rotPorts Cat ws c₁)) (sideAdjE Cat ws oL))))) (.tensor (.comp (.tensor (sideInclE Cat ws oR) (Cat.idPorts ws (rotPorts Cat ws c₁))) (.comp (sideChainE Cat ws oR (ss.map Prod.fst) (rotPorts Cat ws c₁)) (.tensor (Cat.idPorts ws (rotPorts Cat ws c₁)) (sideAdjE Cat ws oR)))) (Cat.idPorts ws (Cat.ports ws cLt.2)))) (Cat.idPorts ws (Cat.ports ws c₁))) (.comp (.tensor (Cat.idPorts ws (dualPorts (Cat.ports ws c₁))) (.tensor (flatten Cat ws (dJ.term (plusKinds Cat ws))) (Cat.idPorts ws (Cat.ports ws c₁)))) (.tensor (Cat.capPorts ws (Cat.ports ws c₁)) (Cat.idPorts ws (Cat.ports ws c₂ ++ (Cat.ports ws c₁))))))) ((optK kLi oL ++ sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ optK kLa oL) ++ (optK kRi oR ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ optK kRa oR) ++ kJ) := by
  have gL := deq_rotSideRegrouped Cat ws Dt c₁ oL (ss.map Prod.snd) kaL kiL 1 kLi kLa hSL hNL
  have gR := deq_rotSideRegrouped Cat ws Dt c₁ oR (ss.map Prod.fst) kaR kiR 1 kRi kRa hSR hNR
  have kgL := kOk_rotSideRegrouped Cat ws c₁ oL (ss.map Prod.snd) kaL kiL 1 kLi kLa hSL (fun h => (hNL h).1)
  have kgR := kOk_rotSideRegrouped Cat ws c₁ oR (ss.map Prod.fst) kaR kiR 1 kRi kRa hSR (fun h => (hNR h).1)
  have hINR := unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws cR.1)
  have hIMLt := unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws cLt.2)
  have hIPp := unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws c₁)
  have hINRL := unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws (cR.1 ++ cL.1))
  have dG := deq_comp (DEq.unit_tensor hINR gL) (DEq.tensor_unit hIMLt gR kgR hkSR) (kgL.unit_tensor hINR)
    (hkSL.unit_tensor hINR)
  have kG := (kgL.unit_tensor hINR).comp (kgR.tensor_unit hIMLt)
  have kG' := (hkSL.unit_tensor hINR).comp (hkSR.tensor_unit hIMLt)
  have kcupsP : KOk P.X (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁))) [] :=
    kOk_of_count (by rw [plusVarCount_cupPorts]; rfl)
  have dT := DEq.tensor_unit hIPp dG kG kG'
  have d2 := deq_comp dT (DEq.refl (.comp (.tensor (Cat.idPorts ws (dualPorts (Cat.ports ws c₁))) (.tensor (flatten Cat ws (dJ.term (plusKinds Cat ws))) (Cat.idPorts ws (Cat.ports ws c₁))))
    (.tensor (Cat.capPorts ws (Cat.ports ws c₁)) (Cat.idPorts ws (Cat.ports ws c₂ ++ (Cat.ports ws c₁))))) kJ) (kG.tensor_unit hIPp)
    (kG'.tensor_unit hIPp)
  have d3 := deq_comp (DEq.refl (.tensor (Cat.idPorts ws (Cat.ports ws (cR.1 ++ cL.1))) (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁)))) [])
    d2 (kcupsP.unit_tensor hINRL) (kcupsP.unit_tensor hINRL)
  exact d3.keys (by simp) (by simp)

variable (Cat ws Dt) in
/-- **The conditions of the regrouping** of the disc of the map of a rotated form, with its sides `oR`, `oL`, its seams
`ss`, the items `c₁`, `c₂` of the target of its map, the items `cR`, `cL`, `cLt` of the sides and the disc `dJ` of its
map, keyed by `kRi`, `kLi` (the inclusions), `kLa`, `kRa` (their adjoints), `kJ` (the map) and `kaR`, `kiR`, `kaL`,
`kiL` (the seams): the product law of the passages, the conditions on the cups, the ports and the seams of the wraps,
on the inclusions and their adjoints (keys, words, right-linearity; commuting with the left action and keeping the
permutation of their words for the left side), on the chains of the sides, and the words of the units. -/
structure RotRegroupHyps (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (cR cL cLt : List Item × List Item) (dJ : Disc Letter (Piece P))
    (kRi kLi kLa kRa kJ : List PlusVarKey) (kaR kiR kaL kiL : ℕ → List PlusVarKey) : Prop where
  passLeft : ∀ l a, (Dt.P l a).PassLeft (Dt.R.regAlgebra Dt.laws)
  cups : CupsOK Cat ws Dt
  wraps : WrapsOK Cat ws Dt oR oL kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1
  listAR : Cat.Listed (rotSideColours Cat oR)
  listAL : Cat.Listed (rotSideColours Cat oL)
  listSL : Cat.Listed (sideSrc oL)
  listTL : Cat.Listed (sideTgt oL)
  inclR : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.incl.expr kRi ∧ Words P.X (Cat.plusProgram ws) r.incl.expr (lw r.incl.src) (lw (rotSideColours Cat oR)) ∧
    RLc Dt P.X (Cat.plusProgram ws) r.incl.expr kRi
  inclL : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.incl.expr kLi ∧ Words P.X (Cat.plusProgram ws) l.incl.expr (lw l.incl.src) (lw (rotSideColours Cat oL)) ∧
    RLc Dt P.X (Cat.plusProgram ws) l.incl.expr kLi ∧ LCc Dt P.X (Cat.plusProgram ws) l.incl.expr kLi ∧ UTc Dt P.X (Cat.plusProgram ws) l.incl.expr
  adjL : ∀ l, oL = some l → KOk P.X (Cat.plusProgram ws) l.adj.expr kLa ∧ Words P.X (Cat.plusProgram ws) l.adj.expr (lw (rotSideColours Cat oL)) (lw l.adj.tgt) ∧
    LCc Dt P.X (Cat.plusProgram ws) l.adj.expr kLa ∧ UTc Dt P.X (Cat.plusProgram ws) l.adj.expr
  adjR : ∀ r, oR = some r → KOk P.X (Cat.plusProgram ws) r.adj.expr kRa ∧ InWord (Cat := Cat) (ws := ws) r.adj.expr (lw (rotSideColours Cat oR))
  mapK : KOk P.X (Cat.plusProgram ws) (flatten Cat ws (dJ.term (plusKinds Cat ws))) kJ
  mapIn : InWord (Cat := Cat) (ws := ws) (flatten Cat ws (dJ.term (plusKinds Cat ws))) (lw (sideTgt oR ++ sideTgt oL))
  chainL : ∀ sp, oL = some sp → ChainSeams (ss.map Prod.snd) (rotPorts Cat ws c₁) ∧ ChainSeamKeys Cat ws kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1
  chainR : ∀ sp, oR = some sp → ChainSeams (ss.map Prod.fst) (rotPorts Cat ws c₁) ∧ ChainSeamKeys Cat ws kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1
  noneL : oL = none → (∀ x ∈ ss.map Prod.snd, x = none) ∧ (∀ q ∈ (rotPorts Cat ws c₁), Cat.Listed (Cat.pws ws [q]))
  noneR : oR = none → (∀ x ∈ ss.map Prod.fst, x = none) ∧ (∀ q ∈ (rotPorts Cat ws c₁), Cat.Listed (Cat.pws ws [q]))
  wordQp : lw (P := P) (Cat.pws ws (dualPorts (Cat.ports ws c₁))) = lw (Cat.pws ws (rotPorts Cat ws c₁))
  wordPp : lw (P := P) (Cat.pws ws (Cat.ports ws c₁)) = lw (Cat.pws ws (dualPorts (rotPorts Cat ws c₁)))
  wordNR : lw (P := P) (Cat.pws ws (Cat.ports ws cR.1)) = lw (sideSrc oR)
  wordNRL : lw (P := P) (Cat.pws ws (Cat.ports ws (cR.1 ++ cL.1))) = lw (sideSrc oR) ++ lw (sideSrc oL)
  wordML : lw (P := P) (Cat.pws ws (Cat.ports ws cLt.2)) = lw (sideTgt oL)
  wordR2 : lw (P := P) (Cat.pws ws (Cat.ports ws c₂ ++ (Cat.ports ws c₁))) = lw (Cat.pws ws (Cat.ports ws c₂)) ++
    lw (Cat.pws ws (dualPorts (rotPorts Cat ws c₁)))
  wordRt : lw (P := P) (Cat.pws ws (Cat.ports ws c₂) ++ Cat.pws ws (Cat.ports ws c₁)) = lw (Cat.pws ws (Cat.ports ws c₂)) ++
    lw (Cat.pws ws (dualPorts (rotPorts Cat ws c₁)))
  listRt : Cat.Listed (Cat.pws ws (Cat.ports ws c₂) ++ Cat.pws ws (Cat.ports ws c₁))
  ecups : DEq Dt P.X (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁))) [] (Cat.cupPorts ws (rotPorts Cat ws c₁)) []
  ecap : DEq Dt P.X (Cat.plusProgram ws) (Cat.capPorts ws (Cat.ports ws c₁)) [] (Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁)))) []

variable (Cat ws Dt) in
/-- **The disc of the map of a rotated form with the seams agrees with its regrouping** (Lemma 14.43, the disc of the
map of a form), under the conditions of the regrouping. -/
theorem deq_rotDisc_regrouped (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) (cR cL cLt : List Item × List Item) (dJ : Disc Letter (Piece P))
    (kRi kLi kLa kRa kJ : List PlusVarKey) (kaR kiR kaL kiL : ℕ → List PlusVarKey)
    (h : RotRegroupHyps Cat ws Dt oR oL ss c₁ c₂ cR cL cLt dJ kRi kLi kLa kRa kJ kaR kiR kaL kiL) :
    DEq Dt P.X (Cat.plusProgram ws) (flatten Cat ws ((rotDisc' Cat ws oR oL ss c₁ c₂ dJ).term (plusKinds Cat ws))) (optK kRi oR ++ optK kLi oL ++ wrapsK kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 ++ optK kLa oL ++ optK kRa oR ++ kJ)
      (rotRegroupedE Cat ws oR oL (ss.map Prod.fst) (ss.map Prod.snd) (c₁, c₂) cR cL cLt (flatten Cat ws (dJ.term (plusKinds Cat ws)))) ((optK kLi oL ++ sideChainK kaL kiL (ss.map Prod.snd) (rotPorts Cat ws c₁) 1 ++ optK kLa oL) ++ (optK kRi oR ++ sideChainK kaR kiR (ss.map Prod.fst) (rotPorts Cat ws c₁) 1 ++ optK kRa oR) ++ kJ) := by
  have hP := h.passLeft
  have hQne := rotPorts_ne_nil Cat ws c₁
  -- the reduction of the disc with the seams
  have dL := deq_rotDisc_lhs Cat ws Dt hP h.cups oR oL ss c₁ c₂ dJ kRi kLi kLa kRa kJ kaR kiR kaL kiL h.wraps h.listAR
    h.listAL h.listSL h.listTL (fun r hr => (h.inclR r hr).1) (fun l hl => (h.inclL l hl).1)
    (fun l hl => (h.adjL l hl).1) (fun r hr => (h.adjR r hr).1) h.mapK
    (fun l hl => fun u v x p hx => ((h.inclL l hl).2.1 u v x p hx).1) (fun r hr => (h.adjR r hr).2) h.mapIn
  -- the reduction of the regrouped disc
  obtain ⟨kCL', wCL, lCL, uCL⟩ := sideChainL_ok Cat ws Dt hP oR oL kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 hQne h.wraps
  obtain ⟨wCR, rCR⟩ := sideChainR_ok Cat ws Dt hP oR oL kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 hQne h.wraps
  have kCR' := sideChainR_kOk Cat ws Dt oR oL kaR kiR kaL kiL ss (rotPorts Cat ws c₁) 1 hQne h.wraps
  have hIQ := unitOn_idPorts (Dt := Dt) Cat ws (rotPorts Cat ws c₁)
  -- the pieces of the sides
  have kinR : KOk P.X (Cat.plusProgram ws) (sideInclE Cat ws oR) (optK kRi oR) := by
    rcases oR with _ | r
    · exact kOk_ident []
    · exact (h.inclR r rfl).1
  have kinL : KOk P.X (Cat.plusProgram ws) (sideInclE Cat ws oL) (optK kLi oL) := by
    rcases oL with _ | l
    · exact kOk_ident []
    · exact (h.inclL l rfl).1
  have kadL : KOk P.X (Cat.plusProgram ws) (sideAdjE Cat ws oL) (optK kLa oL) := by
    rcases oL with _ | l
    · exact kOk_ident []
    · exact (h.adjL l rfl).1
  have kadR : KOk P.X (Cat.plusProgram ws) (sideAdjE Cat ws oR) (optK kRa oR) := by
    rcases oR with _ | r
    · exact kOk_ident []
    · exact (h.adjR r rfl).1
  have hu0 := unitOn_wrapI (Dt := Dt) Cat ws (w := []) (by simp)
  have winR : Words P.X (Cat.plusProgram ws) (sideInclE Cat ws oR) (lw (sideSrc oR)) (lw (rotSideColours Cat oR)) := by
    rcases oR with _ | r
    · exact hu0.words
    · exact (h.inclR r rfl).2.1
  have winL : Words P.X (Cat.plusProgram ws) (sideInclE Cat ws oL) (lw (sideSrc oL)) (lw (rotSideColours Cat oL)) := by
    rcases oL with _ | l
    · exact hu0.words
    · exact (h.inclL l rfl).2.1
  have wadL : Words P.X (Cat.plusProgram ws) (sideAdjE Cat ws oL) (lw (rotSideColours Cat oL)) (lw (sideTgt oL)) := by
    rcases oL with _ | l
    · exact hu0.words
    · exact (h.adjL l rfl).2.1
  have rinR : RLc Dt P.X (Cat.plusProgram ws) (sideInclE Cat ws oR) (optK kRi oR) := by
    rcases oR with _ | r
    · exact rLc_nil _
    · exact (h.inclR r rfl).2.2
  have rinL : RLc Dt P.X (Cat.plusProgram ws) (sideInclE Cat ws oL) (optK kLi oL) := by
    rcases oL with _ | l
    · exact rLc_nil _
    · exact (h.inclL l rfl).2.2.1
  have linL : LCc Dt P.X (Cat.plusProgram ws) (sideInclE Cat ws oL) (optK kLi oL) := by
    rcases oL with _ | l
    · exact hu0.lcc
    · exact (h.inclL l rfl).2.2.2.1
  have uinL : UTc Dt P.X (Cat.plusProgram ws) (sideInclE Cat ws oL) := by
    rcases oL with _ | l
    · exact hu0.utc
    · exact (h.inclL l rfl).2.2.2.2
  have ladL : LCc Dt P.X (Cat.plusProgram ws) (sideAdjE Cat ws oL) (optK kLa oL) := by
    rcases oL with _ | l
    · exact hu0.lcc
    · exact (h.adjL l rfl).2.2.1
  have uadL : UTc Dt P.X (Cat.plusProgram ws) (sideAdjE Cat ws oL) := by
    rcases oL with _ | l
    · exact hu0.utc
    · exact (h.adjL l rfl).2.2.2
  obtain ⟨wcups, kcups, lcups, ucups⟩ := h.cups (rotPorts Cat ws c₁)
  -- the sides written out
  have kSL := (kinL.tensor_unit hIQ).comp (kCL'.comp (kadL.unit_tensor hIQ))
  have kSR := (kinR.tensor_unit hIQ).comp (kCR'.comp (kadR.unit_tensor hIQ))
  have dR := deq_rotRegroupedE_rhs Cat ws Dt oR oL ss c₁ c₂ cR cL cLt dJ kRi kLi kLa kRa kJ kaR kiR kaL kiL
    (fun sp hsp => ⟨(h.chainL sp hsp).1, (h.chainL sp hsp).2, (h.inclL sp hsp).1, (h.adjL sp hsp).1⟩)
    (fun hn => ⟨(h.noneL hn).1, (h.noneL hn).2, h.wordQp⟩)
    (fun sp hsp => ⟨(h.chainR sp hsp).1, (h.chainR sp hsp).2, (h.inclR sp hsp).1, (h.adjR sp hsp).1⟩)
    (fun hn => ⟨(h.noneR hn).1, (h.noneR hn).2, h.wordQp⟩)
    (KOk.of_eq kSL (by simp)) (KOk.of_eq kSR (by simp))
  -- the units
  have hNR := (unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws cR.1)).of_eq h.wordNR
  have hNL := unitOn_wrapI (Dt := Dt) Cat ws h.listSL
  have hNRL := (unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws (cR.1 ++ cL.1))).of_eq h.wordNRL
  have hA := (unitOn_wrapI (Dt := Dt) Cat ws (w := (rotSideColours Cat oR) ++ (rotSideColours Cat oL)) (by simp [h.listAR, h.listAL])).of_eq List.map_append
  have hAR := unitOn_wrapI (Dt := Dt) Cat ws h.listAR
  have hAL := unitOn_wrapI (Dt := Dt) Cat ws h.listAL
  have hML := unitOn_wrapI (Dt := Dt) Cat ws h.listTL
  have hMLt := (unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws cLt.2)).of_eq h.wordML
  have hQp := (unitOn_idPorts (Dt := Dt) Cat ws (dualPorts (Cat.ports ws c₁))).of_eq h.wordQp
  have hQd := unitOn_idPorts (Dt := Dt) Cat ws (dualPorts (rotPorts Cat ws c₁))
  have hPp := (unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws c₁)).of_eq h.wordPp
  have hP2 := unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws c₂)
  have hRt := (unitOn_wrapI (Dt := Dt) Cat ws h.listRt).of_eq h.wordRt
  have hR2 := (unitOn_idPorts (Dt := Dt) Cat ws (Cat.ports ws c₂ ++ (Cat.ports ws c₁))).of_eq h.wordR2
  have kcap : KOk P.X (Cat.plusProgram ws) (Cat.capPorts ws (leafPorts Cat ws (Cat.pws ws (Cat.ports ws c₁)))) [] :=
    kOk_of_count (by rw [plusVarCount_capPorts]; rfl)
  have kcupsP : KOk P.X (Cat.plusProgram ws) (Cat.cupPorts ws (dualPorts (Cat.ports ws c₁))) [] := kOk_of_count (by rw [plusVarCount_cupPorts]; rfl)
  have kcapP : KOk P.X (Cat.plusProgram ws) (Cat.capPorts ws (Cat.ports ws c₁)) [] := kOk_of_count (by rw [plusVarCount_capPorts]; rfl)
  have dO := outer_deq hP hu0 hNR hNL hNRL hA hAR hAL hML hMLt hIQ hQp hQd hPp hP2 hRt hR2 winR winL wcups wCL wCR
    wadL kinR kinL kcups kCL' kCR' kadL kadR h.mapK kcap kcupsP kcapP h.ecups h.ecap rinR rinL rCR lcups ucups linL
    uinL lCL uCL ladL uadL
  exact (dL.trans dO).trans (dR.symm.keys (by simp) (by simp))

end SymPlGH.Paper.Section14Composite
