module

public import SymPlGH.Paper.Section14PlusRotRegroupWrapsInd

/-!
# The chain of a side of the regrouped disc (proof of Lemma 14.36, with Lemma 14.43)

The chain of a side (`rotChainE`, the blocks of its ports chained through the seams) agrees with the inclusion of the
side beside the ports, then the side crossing the ports (`sideChainE`), then the ports beside the adjoint of the
inclusion (`deq_rotChainE`): the same parts, grouped differently.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record

attribute [local instance] Classical.propDecidable

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} (Dt : PTData P.R.signature d)

/-- **The seams of a chain are present** at every gap between two ports. -/
def ChainSeams : List (Option (RotSide P)) → List (ℕ × Bool) → Prop
  | _, [] => True
  | _, [_] => True
  | ss, _ :: q' :: rest => (∃ sm, ss.head? = some (some sm)) ∧ ChainSeams ss.tail (q' :: rest)

/-- **The keys of the seams of a chain fit them.** -/
def ChainSeamKeys (ka ki : ℕ → List PlusVarKey) : List (Option (RotSide P)) → List (ℕ × Bool) → ℕ → Prop
  | _, [], _ => True
  | _, [_], _ => True
  | ss, _ :: q' :: rest, m => (∀ sm, ss.head? = some (some sm) → KOk P.X (Cat.plusProgram ws) sm.adj.expr (ka m) ∧
      KOk P.X (Cat.plusProgram ws) sm.incl.expr (ki m)) ∧ ChainSeamKeys ka ki ss.tail (q' :: rest) (m + 1)

variable {Cat ws}

theorem kOk_crossChi (s : Bool) (q : ℕ × Bool) :
    KOk P.X (Cat.plusProgram ws) (.tensor (.identity (Cat.colourPort ws s true)) (Cat.crossRight ws s false [q])) [] :=
  kOk_of_count (by simp [plusVarCount, plusVarCount_crossRight])

theorem kOk_crossDualChi (s : Bool) (q : ℕ × Bool) :
    KOk P.X (Cat.plusProgram ws) (.tensor (crossDualExpr Cat ws s [q]) (.identity (Cat.colourPort ws s false))) [] :=
  kOk_of_count (by simp [plusVarCount, crossDualExpr, plusVarCount_crossLeft, plusVarCount_idPorts])

theorem kOk_sideChi_some (sp : RotSide P) (q : ℕ × Bool) :
    KOk P.X (Cat.plusProgram ws) (flatten Cat ws (sideChi Cat ws q (some sp))) [] :=
  (kOk_crossChi (Cat := Cat) (ws := ws) sp.side q).comp (kOk_crossDualChi sp.side q)

theorem kOk_idPorts (ps : List (ℕ × Bool)) : KOk P.X (Cat.plusProgram ws) (Cat.idPorts ws ps) [] :=
  kOk_of_count (by rw [plusVarCount_idPorts]; rfl)

/-- The keys of a side crossing the ports fit it. -/
theorem kOk_sideChainE_some (sp : RotSide P) (ka ki : ℕ → List PlusVarKey) :
    ∀ (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ), Q ≠ [] → ChainSeamKeys Cat ws ka ki ss Q m →
      KOk P.X (Cat.plusProgram ws) (sideChainE Cat ws (some sp) ss Q) (sideChainK ka ki ss Q m)
  | _, [], _, h, _ => absurd rfl h
  | _, [q], _, _, _ => kOk_sideChi_some sp q
  | ss, q :: q' :: rest, m, _, hK => by
      obtain ⟨hK1, hK'⟩ := hK
      have ih := kOk_sideChainE_some sp ka ki ss.tail (q' :: rest) (m + 1) (List.cons_ne_nil _ _) hK'
      have hsk := kOk_sideSeamE (Cat := Cat) (ws := ws) (ka := ka m) (ki := ki m) (s := ss.headD none)
        (fun sm h => hK1 sm (by cases ss <;> simp_all))
      simp only [sideChainE, sideChainK]
      exact KOk.of_eq (KOk.comp (KOk.tensor (kOk_sideChi_some sp q) (kOk_idPorts _))
        (KOk.tensor (kOk_idPorts [q]) (KOk.comp (KOk.tensor hsk (kOk_idPorts _)) ih))) (by simp)

variable (Cat ws) in
/-- **The chain of a side** agrees with its inclusion beside the ports, the side crossing the ports, then the ports
beside the adjoint of its inclusion. -/
theorem deq_rotChainE (sp : RotSide P) (ka ki : ℕ → List PlusVarKey) :
    ∀ (incl adj : Piece P) (kIn kAd : List PlusVarKey) (ss : List (Option (RotSide P))) (Q : List (ℕ × Bool)) (m : ℕ),
      Q ≠ [] → ChainSeams ss Q → ChainSeamKeys Cat ws ka ki ss Q m →
      KOk P.X (Cat.plusProgram ws) incl.expr kIn → KOk P.X (Cat.plusProgram ws) adj.expr kAd →
      DEq Dt P.X (Cat.plusProgram ws) (rotChainE Cat ws sp.side incl ss adj Q) (kIn ++ sideChainK ka ki ss Q m ++ kAd)
        (.comp (.tensor incl.expr (Cat.idPorts ws Q)) (.comp (sideChainE Cat ws (some sp) ss Q)
          (.tensor (Cat.idPorts ws Q) adj.expr))) (kIn ++ sideChainK ka ki ss Q m ++ kAd)
  | _, _, _, _, _, [], _, h, _, _, _, _ => absurd rfl h
  | incl, adj, kIn, kAd, ss, [q], m, _, _, _, hI, hA => by
      have hIq := unitOn_idPorts (Dt := Dt) Cat ws [q]
      have k1 := hI.tensor_unit hIq
      have k2 := kOk_crossChi (Cat := Cat) (ws := ws) sp.side q
      have k3 := kOk_crossDualChi (Cat := Cat) (ws := ws) sp.side q
      have k4 := hA.unit_tensor hIq
      have hR : rotChainE Cat ws sp.side incl ss adj [q] = rotBlockE Cat ws sp.side incl adj q := by
        rcases ss with _ | ⟨_ | _, _⟩ <;> rfl
      rw [hR]
      have e := (deq_comp_assoc (Dt := Dt) _ _ (.tensor (Cat.idPorts ws [q]) adj.expr) [] [] kAd k2 k3).symm
      exact (deq_comp (DEq.refl _ kIn) e k1 k1).keys (k₁ := kIn ++ sideChainK ka ki ss [q] m ++ kAd)
        (k₁' := kIn ++ sideChainK ka ki ss [q] m ++ kAd) (by simp [sideChainK]) (by simp [sideChainK])
  | incl, adj, kIn, kAd, ss, q :: q' :: rest, m, _, hS, hK, hI, hA => by
      obtain ⟨⟨sm, hsm⟩, hS'⟩ := hS
      obtain ⟨hK1, hK'⟩ := hK
      obtain ⟨ksa, ksi⟩ := hK1 sm hsm
      obtain ⟨ss0, rfl⟩ : ∃ ss0, ss = some sm :: ss0 := by
        cases ss with
        | nil => simp at hsm
        | cons x ss0 => simp at hsm; exact ⟨ss0, by rw [hsm]⟩
      have ih := deq_rotChainE sp ka ki sm.incl adj (ki m) kAd ss0 (q' :: rest) (m + 1) (List.cons_ne_nil _ _) hS' hK'
        ksi hA
      have hIq := unitOn_idPorts (Dt := Dt) Cat ws [q]
      have hIr := unitOn_idPorts (Dt := Dt) Cat ws (q' :: rest)
      have hIQ := unitOn_idPorts (Dt := Dt) Cat ws (q :: q' :: rest)
      have k2 := kOk_crossChi (Cat := Cat) (ws := ws) sp.side q
      have k3 := kOk_crossDualChi (Cat := Cat) (ws := ws) sp.side q
      have kCLr := kOk_sideChainE_some (Cat := Cat) (ws := ws) sp ka ki ss0 (q' :: rest) (m + 1)
        (List.cons_ne_nil _ _) hK'
      -- the layers
      have kL1 : KOk P.X (Cat.plusProgram ws) (.tensor (.tensor incl.expr (Cat.idPorts ws [q]))
          (Cat.idPorts ws (q' :: rest))) kIn := (hI.tensor_unit hIq).tensor_unit hIr
      have kL2 := k2.tensor_unit hIr
      have kL3 := k3.tensor_unit hIr
      have kL4 : KOk P.X (Cat.plusProgram ws) (.tensor (.tensor (Cat.idPorts ws [q]) sm.adj.expr)
          (Cat.idPorts ws (q' :: rest))) (ka m) := (ksa.unit_tensor hIq).tensor_unit hIr
      have kL5 : KOk P.X (Cat.plusProgram ws) (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr
          (Cat.idPorts ws (q' :: rest)))) (ki m) := (ksi.tensor_unit hIr).unit_tensor hIq
      have kL6 := kCLr.unit_tensor hIq
      have kL7 : KOk P.X (Cat.plusProgram ws) (.tensor (Cat.idPorts ws [q]) (.tensor (Cat.idPorts ws (q' :: rest))
          adj.expr)) kAd := (hA.unit_tensor hIr).unit_tensor hIq
      have kR1 := hI.tensor_unit hIQ
      have kR4 : KOk P.X (Cat.plusProgram ws) (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr
          (Cat.idPorts ws (q' :: rest)))) (ka m) := (ksa.tensor_unit hIr).unit_tensor hIq
      have kR7 := hA.unit_tensor hIQ
      -- the left side: the block beside the later ports, then the first port beside the chain of the later ports
      have e1 : DEq Dt P.X (Cat.plusProgram ws)
          (.tensor (rotBlockE Cat ws sp.side incl sm.adj q) (Cat.idPorts ws (q' :: rest))) (kIn ++ ka m)
          (layChain (.tensor (.tensor incl.expr (Cat.idPorts ws [q])) (Cat.idPorts ws (q' :: rest)), kIn)
            [(.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q]))
              (Cat.idPorts ws (q' :: rest)), []),
             (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false)))
              (Cat.idPorts ws (q' :: rest)), []),
             (.tensor (.tensor (Cat.idPorts ws [q]) sm.adj.expr) (Cat.idPorts ws (q' :: rest)), ka m)]) (kIn ++ ka m) := by
        have f1 := deq_comp_unit (Dt := Dt) _ _ _ kIn (ka m) hIr (hI.tensor_unit hIq)
          (k2.comp (k3.comp (ksa.unit_tensor hIq)))
        have f2 := deq_comp_unit (Dt := Dt) _ _ _ [] (ka m) hIr k2 (k3.comp (ksa.unit_tensor hIq))
        have f3 := deq_comp_unit (Dt := Dt) _ _ _ [] (ka m) hIr k3 (ksa.unit_tensor hIq)
        have kL2' := KOk.tensor k2 (kOk_idPorts (Cat := Cat) (ws := ws) (q' :: rest))
        have kL1' := KOk.tensor (hI.tensor_unit hIq) (kOk_idPorts (Cat := Cat) (ws := ws) (q' :: rest))
        have f23 := f2.trans (deq_comp (DEq.refl _ _) f3 kL2' kL2')
        have f123 := f1.trans (deq_comp (DEq.refl _ _) f23 kL1' kL1')
        exact f123.keys (by simp) (by simp [layKeys])
      have e2 : DEq Dt P.X (Cat.plusProgram ws)
          (.tensor (Cat.idPorts ws [q]) (rotChainE Cat ws sp.side sm.incl ss0 adj (q' :: rest)))
          (ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1) ++ kAd)
          (layChain (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m)
            [(.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)),
              sideChainK ka ki ss0 (q' :: rest) (m + 1)),
             (.tensor (Cat.idPorts ws [q]) (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr), kAd)])
          (ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1) ++ kAd) := by
        have f0 := ih.unit_tensor hIq
        have f1 := deq_unit_comp (Dt := Dt) (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest)))
          (.comp (sideChainE Cat ws (some sp) ss0 (q' :: rest)) (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr))
          (ki m) (sideChainK ka ki ss0 (q' :: rest) (m + 1) ++ kAd) hIq (ksi.tensor_unit hIr)
        have f2 := deq_unit_comp (Dt := Dt) (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest))
          (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr) (sideChainK ka ki ss0 (q' :: rest) (m + 1)) kAd hIq kCLr
        have f12 := f1.trans (deq_comp (DEq.refl _ _) f2 kL5 kL5)
        exact f0.trans (f12.keys (by simp) (by simp [layKeys]))
      have kC1 := KOk.chain (X := P.X) (ws := Cat.plusProgram ws) (.tensor (.tensor incl.expr (Cat.idPorts ws [q])) (Cat.idPorts ws (q' :: rest)), kIn) [(.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (Cat.idPorts ws [q]) sm.adj.expr) (Cat.idPorts ws (q' :: rest)), ka m)] kL1
        (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> assumption)
      have kB : KOk P.X (Cat.plusProgram ws) (.tensor (rotBlockE Cat ws sp.side incl sm.adj q)
          (Cat.idPorts ws (q' :: rest))) (kIn ++ ka m) :=
        KOk.of_eq (KOk.tensor (hI.tensor_unit hIq |>.comp (k2.comp (k3.comp (ksa.unit_tensor hIq))))
          (kOk_idPorts (Cat := Cat) (ws := ws) (q' :: rest))) (by simp)
      have eL := (deq_comp e1 e2 kB (KOk.of_eq kC1 (by simp [layKeys]))).trans
        ((deq_chain_append (Dt := Dt) (.tensor (.tensor incl.expr (Cat.idPorts ws [q])) (Cat.idPorts ws (q' :: rest)), kIn) [(.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (Cat.idPorts ws [q]) sm.adj.expr) (Cat.idPorts ws (q' :: rest)), ka m)] (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m) [(.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)), sideChainK ka ki ss0 (q' :: rest) (m + 1)), (.tensor (Cat.idPorts ws [q]) (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr), kAd)] kL1
          (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl <;> assumption)).keys
          (k₁ := kIn ++ ka m ++ (ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1) ++ kAd))
          (k₁' := kIn ++ ka m ++ (ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1) ++ kAd))
          (by simp [layKeys]) (by simp [layKeys]))
      -- the right side
      have g1 : DEq Dt P.X (Cat.plusProgram ws) (.tensor (.comp (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false)))) (Cat.idPorts ws (q' :: rest))) []
          (.comp (.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest))) (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)))) [] :=
        (deq_comp_unit (Dt := Dt) (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)) [] [] hIr k2 k3).keys (by simp) (by simp)
      have g2 : DEq Dt P.X (Cat.plusProgram ws) (.tensor (sideSeamE Cat ws (some sm)) (Cat.idPorts ws (q' :: rest))) (ka m ++ ki m)
          (.comp (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest))) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest)))) (ka m ++ ki m) :=
        (deq_comp_unit (Dt := Dt) sm.adj.expr sm.incl.expr (Cat.idPorts ws (q' :: rest)) (ka m) (ki m) hIr ksa ksi).keys (by simp) (by simp)
      have kSeam : KOk P.X (Cat.plusProgram ws) (.tensor (sideSeamE Cat ws (some sm)) (Cat.idPorts ws (q' :: rest)))
          (ka m ++ ki m) := (ksa.comp ksi).tensor_unit hIr
      have g3 : DEq Dt P.X (Cat.plusProgram ws) (.tensor (Cat.idPorts ws [q]) (.comp (.tensor (sideSeamE Cat ws (some sm)) (Cat.idPorts ws (q' :: rest)))
          (sideChainE Cat ws (some sp) ss0 (q' :: rest)))) (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1))
          (.comp (.tensor (Cat.idPorts ws [q]) (.tensor (sideSeamE Cat ws (some sm)) (Cat.idPorts ws (q' :: rest))))
            (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)))) (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) :=
        (deq_unit_comp (Dt := Dt) (Cat.idPorts ws [q]) (.tensor (sideSeamE Cat ws (some sm)) (Cat.idPorts ws (q' :: rest)))
          (sideChainE Cat ws (some sp) ss0 (q' :: rest)) (ka m ++ ki m) (sideChainK ka ki ss0 (q' :: rest) (m + 1)) hIq kSeam).keys
          (by simp) (by simp)
      have g4 : DEq Dt P.X (Cat.plusProgram ws) (.tensor (Cat.idPorts ws [q]) (.comp (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest)))
          (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))))) (ka m ++ ki m)
          (.comp (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest)))) (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))))) (ka m ++ ki m) :=
        (deq_unit_comp (Dt := Dt) (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest))) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))) (ka m) (ki m) hIq
          (ksa.tensor_unit hIr)).keys (by simp) (by simp)
      have g24 := (g2.unit_tensor hIq).trans g4
      have g34 := g3.trans (deq_comp g24 (DEq.refl _ _) (kSeam.unit_tensor hIq) (kR4.comp kL5))
      have kChiIR := (kOk_sideChi_some (Cat := Cat) (ws := ws) sp q).tensor_unit hIr
      have gSC := deq_comp g1 g34 kChiIR (kL2.comp kL3)
      have e5 := deq_chain_append (Dt := Dt) (.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)) [(.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey))] (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest))), ka m) [(.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m), (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)), sideChainK ka ki ss0 (q' :: rest) (m + 1))] kL2
        (by intro l hl; simp at hl; subst hl; assumption)
      have e6 := deq_chain_append (Dt := Dt) (.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)) [(.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest))), ka m), (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m), (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)), sideChainK ka ki ss0 (q' :: rest) (m + 1))] (.tensor (Cat.idPorts ws (q :: q' :: rest)) adj.expr, kAd) [] kL2
        (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl <;> assumption)
      have kC5 := KOk.chain (X := P.X) (ws := Cat.plusProgram ws) (.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)) [(.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest))), ka m), (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m), (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)), sideChainK ka ki ss0 (q' :: rest) (m + 1))] kL2
        (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl <;> assumption)
      have eA := deq_comp (DEq.refl (.comp (.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest))) (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)))) ([] ++ []))
        (deq_comp_assoc (Dt := Dt) (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest)))) (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))))
          (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest))) (ka m) (ki m)
          (sideChainK ka ki ss0 (q' :: rest) (m + 1)) kR4 kL5) (kL2.comp kL3) (kL2.comp kL3)
      have gC := (((gSC.trans eA).trans e5).keys (k₁ := ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) (k₁' := ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1))
        (by simp) (by simp [layKeys]))
      have kSC := KOk.of_eq (k' := ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1))
        (kChiIR.comp ((kSeam.comp kCLr).unit_tensor hIq)) (by simp)
      have gR := deq_comp (DEq.refl _ kIn) ((deq_comp gC (DEq.refl _ kAd) kSC (KOk.of_eq kC5 (by simp [layKeys]))).trans
        (e6.keys (k₁ := ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1) ++ kAd) (k₁' := ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1) ++ kAd)
          (by simp [layKeys]) (by simp [layKeys]))) kR1 kR1
      -- the layers that differ by their units
      have hIQ' : UnitOn Dt P.X (Cat.plusProgram ws) (Cat.idPorts ws (q :: q' :: rest)) (lw (Cat.pws ws [q]) ++ lw (Cat.pws ws (q' :: rest))) := by
        rw [← lw_pws_cons]; exact hIQ
      have r1 : DEq Dt P.X (Cat.plusProgram ws) (.tensor (.tensor incl.expr (Cat.idPorts ws [q])) (Cat.idPorts ws (q' :: rest))) kIn (.tensor incl.expr (Cat.idPorts ws (q :: q' :: rest))) kIn :=
        ((deq_tensor_assoc (Dt := Dt) incl.expr (Cat.idPorts ws [q]) (Cat.idPorts ws (q' :: rest)) kIn [] [] hI hIq.kOk).keys (k₁ := kIn) (k₁' := kIn) (by simp) (by simp)).trans
          ((deq_tensor (DEq.refl incl.expr kIn) (deq_unit (hIq.tensor hIr) hIQ') hI hI).keys (k₁ := kIn) (k₁' := kIn) (by simp) (by simp))
      have r4 : DEq Dt P.X (Cat.plusProgram ws) (.tensor (.tensor (Cat.idPorts ws [q]) sm.adj.expr) (Cat.idPorts ws (q' :: rest))) (ka m) (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest)))) (ka m) :=
        (deq_tensor_assoc (Dt := Dt) (Cat.idPorts ws [q]) sm.adj.expr (Cat.idPorts ws (q' :: rest)) [] (ka m) [] hIq.kOk ksa).keys (k₁ := (ka m)) (k₁' := (ka m)) (by simp) (by simp)
      have r7 : DEq Dt P.X (Cat.plusProgram ws) (.tensor (Cat.idPorts ws [q]) (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr)) kAd (.tensor (Cat.idPorts ws (q :: q' :: rest)) adj.expr) kAd :=
        ((deq_tensor_assoc (Dt := Dt) (Cat.idPorts ws [q]) (Cat.idPorts ws (q' :: rest)) adj.expr [] [] kAd hIq.kOk hIr.kOk).symm.keys (k₁ := kAd) (k₁' := kAd) (by simp)
          (by simp)).trans ((deq_tensor (deq_unit (hIq.tensor hIr) hIQ') (DEq.refl adj.expr kAd)
            (hIq.tensor hIr).kOk hIQ.kOk).keys (k₁ := kAd) (k₁' := kAd) (by simp) (by simp))
      have c1 := deq_chain_head (Dt := Dt) (a := (.tensor (.tensor incl.expr (Cat.idPorts ws [q])) (Cat.idPorts ws (q' :: rest)), kIn)) (a' := (.tensor incl.expr (Cat.idPorts ws (q :: q' :: rest)), kIn)) [(.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (Cat.idPorts ws [q]) sm.adj.expr) (Cat.idPorts ws (q' :: rest)), ka m), (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m), (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)), sideChainK ka ki ss0 (q' :: rest) (m + 1)), (.tensor (Cat.idPorts ws [q]) (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr), kAd)] r1 kL1 kR1
      have c4 := deq_chain_at1 (Dt := Dt) (a := (.tensor (.tensor (Cat.idPorts ws [q]) sm.adj.expr) (Cat.idPorts ws (q' :: rest)), ka m)) (a' := (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest))), ka m)) (.tensor incl.expr (Cat.idPorts ws (q :: q' :: rest)), kIn) [(.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey))] [(.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m), (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)), sideChainK ka ki ss0 (q' :: rest) (m + 1)), (.tensor (Cat.idPorts ws [q]) (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr), kAd)] kR1
        (by intro l hl; simp at hl; rcases hl with rfl | rfl <;> assumption) r4 kL4 kR4
      have c7 := deq_chain_at1 (Dt := Dt) (a := (.tensor (Cat.idPorts ws [q]) (.tensor (Cat.idPorts ws (q' :: rest)) adj.expr), kAd)) (a' := (.tensor (Cat.idPorts ws (q :: q' :: rest)) adj.expr, kAd)) (.tensor incl.expr (Cat.idPorts ws (q :: q' :: rest)), kIn) [(.tensor (.tensor (.identity (Cat.colourPort ws sp.side true)) (Cat.crossRight ws sp.side false [q])) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (.tensor (crossDualExpr Cat ws sp.side [q]) (.identity (Cat.colourPort ws sp.side false))) (Cat.idPorts ws (q' :: rest)), ([] : List PlusVarKey)), (.tensor (Cat.idPorts ws [q]) (.tensor sm.adj.expr (Cat.idPorts ws (q' :: rest))), ka m), (.tensor (Cat.idPorts ws [q]) (.tensor sm.incl.expr (Cat.idPorts ws (q' :: rest))), ki m), (.tensor (Cat.idPorts ws [q]) (sideChainE Cat ws (some sp) ss0 (q' :: rest)), sideChainK ka ki ss0 (q' :: rest) (m + 1))] [] kR1
        (by intro l hl; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl <;> assumption) r7 kL7 kR7
      have cc := (c1.trans c4).trans c7
      show DEq Dt P.X (Cat.plusProgram ws)
        (.comp (.tensor (rotBlockE Cat ws sp.side incl sm.adj q) (Cat.idPorts ws (q' :: rest)))
          (.tensor (Cat.idPorts ws [q]) (rotChainE Cat ws sp.side sm.incl ss0 adj (q' :: rest)))) _ _ _
      exact (((eL.keys (k₁ := kIn ++ (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) ++ kAd) (k₁' := kIn ++ (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) ++ kAd) (by simp [sideChainK]) (by simp [layKeys])).trans
        (cc.keys (k₁ := kIn ++ (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) ++ kAd) (k₁' := kIn ++ (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) ++ kAd) (by simp [layKeys]) (by simp [layKeys]))).trans
        (gR.keys (k₁ := kIn ++ (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) ++ kAd) (k₁' := kIn ++ (ka m ++ ki m ++ sideChainK ka ki ss0 (q' :: rest) (m + 1)) ++ kAd) (by simp [layKeys]) (by simp [layKeys])).symm).keys
        (by simp [sideChainK, sideSeamK]) (by simp [sideChainK, sideSeamK])


end SymPlGH.Paper.Section14Composite
