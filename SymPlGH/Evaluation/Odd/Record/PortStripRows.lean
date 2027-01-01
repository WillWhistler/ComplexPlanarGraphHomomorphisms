module

public import SymPlGH.Evaluation.Odd.Record.StripNestRows
public import SymPlGH.Evaluation.Odd.Record.Even.EvenPortNest

/-!
# The probe rows of a word subdivision whose letters depend on the port

Lemma 15.23 (at an outer right block `c`, the column `T_c` is nonzero exactly when
`t_b` is nonzero, `b := l^(-1)(c)`, `l` the block map of `L` at its position, and likewise for the whole word with its
block map; `T_c` is a unitary image of the column `t_b` tensored with a nonzero map, and the update is linear on the
whole column, so no nonzero row cancels; a transport is a word subdivision whose far and dual letters are read at
the running current).

A nested word subdivision whose far and dual letters depend on the port before each letter (`PortNest.nestStrip`, the
form of the transports of Lemma 15.23) has the rule of the subdivisions with fixed letters: its probe row at an output
column is nonzero exactly when the readings of the far and dual letters agree on every letter and the probe row of the
child at the forced block of the column is nonzero (`PortNest.prow_nestStrip_ne_zero_iff`), from the rule of one letter
(`MultLines.prow_letter_ne_zero_iff`), when the gates have the top label `1`, the far and dual letters are lines, the
far lines are total, and the gates satisfy the range condition on the diagonal and kill the rows off it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.PortNest

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {α π : Type}
  (far dualL : α → π → Fin R.letters) (nextPort : α → π → π) {portW : π → List (Fin R.letters)}
  (gate : ∀ (a : α) (P : π), Expr R.signature (portW P) ([far a P] ++ (portW (nextPort a P) ++ [dualL a P])))

/-- **The rule of the column of a word subdivision, on the nested subdivision with letters read at
the port** (Lemma 15.23): the probe row of `nestStrip W Q C` at an output column `c` is nonzero
exactly when the readings of the far and
dual letters agree on every letter (`diagL`) and the probe row of the child at the forced block of `c` is nonzero, when
the letters of the word satisfy `A` and, at the letters satisfying `A` and every port, the gates have the top label
`1`, the far and dual letters are lines, the far lines are total, and the gates satisfy the range condition on the
diagonal and kill the rows off it (`hB`, the rows read at the far slot moved back by the top label
`tC` of the child). -/
theorem prow_nestStrip_ne_zero_iff {A : α → Prop}
    (htop : ∀ a, A a → ∀ Q (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)), R.ConsistentNode laws (gate a Q) ℓg →
      R.topLabel (gate a Q) ℓg = 1)
    (hfar : ∀ a, A a → ∀ Q, M.isLine (far a Q)) (hdual : ∀ a, A a → ∀ Q, M.isLine (dualL a Q))
    (hftot : ∀ a, A a → ∀ Q (i : Fin (R.readerCount (far a Q))) (c₁ : Fin M.blocks),
      ∃ b, M.leftOf [⟨far a Q, i⟩] c₁ = some b)
    {Y : List (Fin R.letters)} (sC : SelWord R) (eC : sC.letters = Y) (hlC : ∀ s ∈ sC, M.isLine s.1) (tC : R.Perms)
    (diagL : (Σ a : Fin R.letters, Fin (R.readerCount a)) → (Σ a : Fin R.letters, Fin (R.readerCount a)) → Prop)
    (hB : ∀ (a : α), A a → ∀ (Q : π) (ℓg : Expr.Labels R.Perms R.readerCount (gate a Q)),
      R.ConsistentNode laws (gate a Q) ℓg →
      ∀ (h : R.Perms) (fi : Fin (R.readerCount (far a Q))) (di : Fin (R.readerCount (dualL a Q))),
      (diagL ⟨far a Q, fi⟩ ⟨dualL a Q, di⟩ → ∀ G : M.PRow,
        (∀ r o q, G ⟨[far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = SelWord.move tC⁻¹ [⟨far a Q, fi⟩] ++ (σ ++ [⟨dualL a Q, di⟩])) →
        M.compP ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])) (ML.lmat (gate a Q) ℓg h) G = 0 →
          ∀ r o q, G ⟨[far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q]), r⟩ o q = 0) ∧
      (¬ diagL ⟨far a Q, fi⟩ ⟨dualL a Q, di⟩ → ∀ G : M.PRow,
        (∀ r o q, G ⟨[far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q]), r⟩ o q ≠ 0 → ∃ σ : SelWord R,
          r.1.1 = SelWord.move tC⁻¹ [⟨far a Q, fi⟩] ++ (σ ++ [⟨dualL a Q, di⟩])) →
        M.compP ([far a Q] ++ (portW (nextPort a Q) ++ [dualL a Q])) (ML.lmat (gate a Q) ℓg h) G = 0)) :
    ∀ (W : List α), (∀ a ∈ W, A a) → ∀ (Q : π) (C : Expr R.signature (portW (innerPort nextPort W Q)) Y)
      (ℓC : Expr.Labels R.Perms R.readerCount C), R.topLabel C ℓC = tC →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W Q C)),
      R.ConsistentNode laws (nestStrip far dualL nextPort gate W Q C) ℓ →
      nestCLab far dualL nextPort gate W Q C ℓ = ℓC →
      ∀ (fs ds : List (Σ a : Fin R.letters, Fin (R.readerCount a)))
        (hfs : fs.map Sigma.fst = lettersAt nextPort far W Q) (hds : ds.map Sigma.fst = lettersAt nextPort dualL W Q)
        (h : R.Perms) (c : Fin M.blocks),
      ML.prow (nestStrip far dualL nextPort gate W Q C) ℓ h (stripSel fs ds sC)
          (letters_stripSel far dualL nextPort W Q fs ds sC Y hfs hds eC) c ≠ 0 ↔
        (∀ x ∈ List.zip fs ds, diagL x.1 x.2) ∧ ∃ b, forcedBlock M ds c = some b ∧ ML.prow C ℓC 1 sC eC b ≠ 0
  | [], _, Q, C, ℓC, _, ℓ, _, hℓ, [], [], _, _, h, c => by
      rw [ML.prow_ne_zero_twist_iff _ ℓ h 1 (stripSel [] [] sC) _ hlC c]
      constructor
      · intro hX
        refine ⟨fun x hx => absurd hx (by simp), c, rfl, ?_⟩
        rw [← hℓ]
        exact hX
      · rintro ⟨-, b, hb, hX⟩
        obtain rfl : c = b := Option.some.inj hb
        rw [← hℓ] at hX
        exact hX
  | [], _, _, _, _, _, _, _, _, _ :: _, _, hfs, _, _, _ => by simp [lettersAt] at hfs
  | [], _, _, _, _, _, _, _, _, [], _ :: _, _, hds, _, _ => by simp [lettersAt] at hds
  | _ :: _, _, _, _, _, _, _, _, _, [], _, hfs, _, _, _ => by simp [lettersAt] at hfs
  | _ :: _, _, _, _, _, _, _, _, _, _ :: _, [], _, hds, _, _ => by simp [lettersAt] at hds
  | a :: W, hW, Q, C, ℓC, htC, ℓ, hc, hℓ, f :: fs, d :: ds, hfs, hds, h, c => by
      have hA : A a := hW a List.mem_cons_self
      have hW' : ∀ b ∈ W, A b := fun b hb => hW b (List.mem_cons_of_mem _ hb)
      obtain ⟨fa, fi⟩ := f
      obtain ⟨da, di⟩ := d
      have hfs₀ := hfs
      have hds₀ := hds
      simp only [lettersAt, List.map_cons, List.cons.injEq] at hfs₀ hds₀
      obtain ⟨hfa, hfs'⟩ := hfs₀
      obtain ⟨hda, hds'⟩ := hds₀
      change fa = far a Q at hfa
      change da = dualL a Q at hda
      subst hfa hda
      have hcN : R.ConsistentNode laws (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ.2.2.2.2.2.1 :=
        hc.2.1.2.1.1
      have hℓN : nestCLab far dualL nextPort gate W (nextPort a Q) C ℓ.2.2.2.2.2.1 = ℓC := hℓ
      have hsN : SelWord.letters (stripSel fs ds sC) = stripOut far dualL nextPort W (nextPort a Q) Y :=
        letters_stripSel far dualL nextPort W (nextPort a Q) fs ds sC Y hfs' hds' eC
      have hmem : ∀ (g : α → π → Fin R.letters), (∀ a, A a → ∀ Q, M.isLine (g a Q)) → ∀ (W' : List α),
          (∀ b ∈ W', A b) → ∀ (Q' : π), ∀ x ∈ lettersAt nextPort g W' Q', M.isLine x := by
        intro g hg W'
        induction W' with
        | nil => intro _ Q' x hx; exact absurd hx List.not_mem_nil
        | cons b W' ih =>
            intro hb Q' x hx
            simp only [lettersAt, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hg b (hb b List.mem_cons_self) Q'
            · exact ih (fun b' hb' => hb b' (List.mem_cons_of_mem _ hb')) (nextPort b Q') x hx
      have hlN : ∀ s ∈ stripSel fs ds sC, M.isLine s.1 :=
        isLine_stripSel fs ds sC (isLine_of_map_fst hfs' (hmem far hfar W hW' (nextPort a Q)))
          (isLine_of_map_fst hds' (hmem dualL hdual W hW' (nextPort a Q))) hlC
      -- the top label of the rest is that of the child
      have htN : R.topLabel (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C)
          (Expr.id [dualL a Q])) ℓ.2.2.2.2 = tC := by
        have e2 : ℓ.2.2.2.2.1 = R.topLabel (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ.2.2.2.2.2.1 *
            ℓ.2.2.2.2.2.2 := hc.2.1.2.1.2.2
        have e4 : ℓ.2.2.2.2.2.2 = 1 := hc.2.1.2.1.2.1
        change ℓ.2.2.2.2.1 = _
        rw [e2, e4, mul_one, topLabel_nestStrip far dualL nextPort gate htop W hW' (nextPort a Q) C _ hcN, hℓN]
        exact htC
      have hstep := ML.prow_letter_ne_zero_iff ⟨far a Q, fi⟩ ⟨dualL a Q, di⟩ (gate a Q)
        (nestStrip far dualL nextPort gate W (nextPort a Q) C) ℓ hc h (stripSel fs ds sC) hsN hlN (hfar a hA Q)
        (hdual a hA Q) (letters_stripSel far dualL nextPort (a :: W) Q _ _ sC Y hfs hds eC) c
        (diagL ⟨far a Q, fi⟩ ⟨dualL a Q, di⟩)
        (fun hn G hG => (hB a hA Q ℓ.2.1 hc.1 h fi di).2 hn G (by rw [htN] at hG; exact hG))
        (fun hy G hG => (hB a hA Q ℓ.2.1 hc.1 h fi di).1 hy G (by rw [htN] at hG; exact hG))
      change ML.prow (Expr.comp (gate a Q) (Expr.tensor (Expr.id [far a Q])
        (Expr.tensor (nestStrip far dualL nextPort gate W (nextPort a Q) C) (Expr.id [dualL a Q])))) ℓ h
        ([⟨far a Q, fi⟩] ++ (stripSel fs ds sC ++ [⟨dualL a Q, di⟩])) _ c ≠ 0 ↔ _
      rw [hstep]
      have IH := fun c₂ => prow_nestStrip_ne_zero_iff htop hfar hdual hftot sC eC hlC tC diagL hB W hW' (nextPort a Q)
        C ℓC htC ℓ.2.2.2.2.2.1 hcN hℓN fs ds hfs' hds' 1 c₂
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, forcedBlock]
      constructor
      · rintro ⟨hdg, c₂, c₁, b, h₂, -, -, hX⟩
        obtain ⟨hall, b', hb', hC⟩ := (IH c₂).mp hX
        exact ⟨⟨hdg, hall⟩, b', by rw [h₂]; exact hb', hC⟩
      · rintro ⟨⟨hdg, hall⟩, b', hb', hC⟩
        rcases h₂ : M.leftOf [⟨dualL a Q, di⟩] c with _ | c₂
        · rw [h₂] at hb'
          exact absurd hb' (by simp)
        · rw [h₂, Option.bind_some] at hb'
          have hX := (IH c₂).mpr ⟨hall, b', hb', hC⟩
          rcases h₁ : M.leftOf (stripSel fs ds sC) c₂ with _ | c₁
          · exact absurd (ML.prow_eq_zero_of_leftOf _ _ 1 _ hsN c₂ h₁) hX
          · obtain ⟨b, hb⟩ := hftot a hA Q fi c₁
            exact ⟨hdg, c₂, c₁, b, rfl, h₁, hb, hX⟩

end SymPlGH.Evaluation.Odd.Record.PortNest
