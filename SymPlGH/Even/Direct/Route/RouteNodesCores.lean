module

public import SymPlGH.Even.Direct.TD.TDWalkConds
public import SymPlGH.Even.Direct.Route.RouteCutIslands
public import SymPlGH.Even.Direct.Route.RouteIslandText
public import SymPlGH.Even.Direct.TD.TDWalkLeaves
public import SymPlGH.Even.Direct.CapsOffRailsC
public import SymPlGH.Even.Direct.MapAddrWords
public import SymPlGH.Even.Direct.Route.RouteLeafOutputs
public import SymPlGH.Even.Direct.Route.RouteLiftPremises

/-!
# The conditions of the walk at the nodes of the island cores

Lemma 14.37, at the lifts of the letters (Section 13).

A condition at every node of an expression holds with a stronger condition implied at every node occurring in it
(`nodesFit_mono_occ`). The conditions at the nodes outside the island cores and at the nodes of the cores hold with a
stronger condition at the nodes of the cores implied at every node of every island core occurring in the expression
(`nodesFitB_mono_cores`). A condition at every node gives the conditions at the blocks with that condition at the
blocks and a condition at the nodes of the island cores implied there (`blocksFit_of_nodesFit`). When the tables of
every label other than the transport label lie inside the island cores, the table entries outside the cores are
transports (`nodesFitB_tdLeafOK`). The conditions outside and inside the cores hold with a weaker condition outside
(`nodesFitB_mono_left`) and give the conditions at the blocks (`blocksFit_of_nodesFitB`). The tokens of a subterm,
and the letters of a selection in it, are at most the tokens of the expression (`tokens_length_le_subAt`,
`select_length_le_subAt`). An oracle fitting an expression fits every word node at its offset (`nodesFit_oracleFits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)

/-- **A condition at every node holds with a stronger condition** implied at every node occurring in the
expression. -/
theorem nodesFit_mono_occ (Q₁ Q₂ : CExpr S → List (Fin d) → ℕ → H → Prop) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      (∀ e y off ρ, COccurs e c → Q₁ e y off ρ → Q₂ e y off ρ) →
      NodesFit outP Q₁ c y off ρ → NodesFit outP Q₂ c y off ρ
  | .comp f g, _, _, _, hQ, h =>
      ⟨hQ _ _ _ _ .refl h.1, nodesFit_mono_occ Q₁ Q₂ f _ _ _ (fun e y off ρ he => hQ e y off ρ (.compL he)) h.2.1,
        nodesFit_mono_occ Q₁ Q₂ g _ _ _ (fun e y off ρ he => hQ e y off ρ (.compR he)) h.2.2⟩
  | .tensor f g, _, _, _, hQ, h =>
      ⟨hQ _ _ _ _ .refl h.1, nodesFit_mono_occ Q₁ Q₂ f _ _ _ (fun e y off ρ he => hQ e y off ρ (.tens_l he)) h.2.1,
        nodesFit_mono_occ Q₁ Q₂ g _ _ _ (fun e y off ρ he => hQ e y off ρ (.tens_r he)) h.2.2⟩
  | .occ _, _, _, _, hQ, h => hQ _ _ _ _ .refl h
  | .read _, _, _, _, hQ, h => hQ _ _ _ _ .refl h
  | .select _, _, _, _, hQ, h => hQ _ _ _ _ .refl h
  | .table _ _ _, _, _, _, hQ, h => hQ _ _ _ _ .refl h
  | .identity _, _, _, _, hQ, h => hQ _ _ _ _ .refl h
  | .cup _, _, _, _, hQ, h => hQ _ _ _ _ .refl h
  | .cap _, _, _, _, hQ, h => hQ _ _ _ _ .refl h

variable (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)

/-- **The conditions at the nodes outside the island cores and at the nodes of the cores hold with a stronger
condition at the nodes of the cores**, implied at every node of every island core occurring in the expression. -/
theorem nodesFitB_mono_cores (Q Q₁' Q₂' : CExpr S → List (Fin d) → ℕ → H → Prop) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      (∀ J, COccurs J c → isIslandC J = true → ∀ e y off ρ, COccurs e J → Q₁' e y off ρ → Q₂' e y off ρ) →
      NodesFitB outP isIslandC Q Q₁' c y off ρ → NodesFitB outP isIslandC Q Q₂' c y off ρ
  | .comp f g, _, _, _, hC, h =>
      ⟨h.1, fun hi => nodesFit_mono_occ outP Q₁' Q₂' _ _ _ _ (fun e y off ρ he => hC _ .refl hi e y off ρ he)
          (h.2.1 hi),
        fun hi => ⟨nodesFitB_mono_cores Q Q₁' Q₂' f _ _ _ (fun J hJ => hC J (.compL hJ)) (h.2.2 hi).1,
          nodesFitB_mono_cores Q Q₁' Q₂' g _ _ _ (fun J hJ => hC J (.compR hJ)) (h.2.2 hi).2⟩⟩
  | .tensor f g, _, _, _, hC, h =>
      ⟨h.1, nodesFitB_mono_cores Q Q₁' Q₂' f _ _ _ (fun J hJ => hC J (.tens_l hJ)) h.2.1,
        nodesFitB_mono_cores Q Q₁' Q₂' g _ _ _ (fun J hJ => hC J (.tens_r hJ)) h.2.2⟩
  | .occ _, _, _, _, _, h => h
  | .read _, _, _, _, _, h => h
  | .select _, _, _, _, _, h => h
  | .table _ _ _, _, _, _, _, h => h
  | .identity _, _, _, _, _, h => h
  | .cup _, _, _, _, _, h => h
  | .cap _, _, _, _, _, h => h

/-- **Outside the island cores the table entries are transports** when the tables of every label other than the
transport label lie inside the island cores: the conditions at the nodes outside the cores hold with `TDLeafOK`. -/
theorem nodesFitB_tdLeafOK {coreL : ℕ → Bool} (trLabel : ℕ) (hcore : ∀ l, l ≠ trLabel → coreL l = true)
    (Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), CExpr.CoreTablesIn coreL isIslandC c →
      NodesFitB outP isIslandC Q Q' c y off ρ →
      NodesFitB outP isIslandC (fun s y off ρ => Q s y off ρ ∧ TDLeafOK trLabel s) Q' c y off ρ
  | .comp f g, _, _, _, hc, h =>
      ⟨⟨h.1, trivial⟩, h.2.1, fun hi => ⟨nodesFitB_tdLeafOK trLabel hcore Q Q' f _ _ _ (hc.comp_left hi) (h.2.2 hi).1,
        nodesFitB_tdLeafOK trLabel hcore Q Q' g _ _ _ (hc.comp_right hi) (h.2.2 hi).2⟩⟩
  | .tensor f g, _, _, _, hc, h =>
      ⟨⟨h.1, trivial⟩, nodesFitB_tdLeafOK trLabel hcore Q Q' f _ _ _ hc.tensor_left h.2.1,
        nodesFitB_tdLeafOK trLabel hcore Q Q' g _ _ _ hc.tensor_right h.2.2⟩
  | .table l _ _, _, _, _, hc, h => by
      refine ⟨h, ?_⟩
      show l = trLabel
      by_contra hne
      have h2 : coreL l = false := hc
      rw [hcore l hne] at h2
      cases h2
  | .occ _, _, _, _, _, h => ⟨h, trivial⟩
  | .read _, _, _, _, _, h => ⟨h, trivial⟩
  | .select _, _, _, _, _, h => ⟨h, trivial⟩
  | .identity _, _, _, _, _, h => ⟨h, trivial⟩
  | .cup _, _, _, _, _, h => ⟨h, trivial⟩
  | .cap _, _, _, _, _, h => ⟨h, trivial⟩

/-- **The conditions at the nodes outside the island cores hold with a weaker condition** implied at every node. -/
theorem nodesFitB_mono_left (Q₁ Q₂ Q' : CExpr S → List (Fin d) → ℕ → H → Prop)
    (hQ : ∀ e y off ρ, Q₁ e y off ρ → Q₂ e y off ρ) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      NodesFitB outP isIslandC Q₁ Q' c y off ρ → NodesFitB outP isIslandC Q₂ Q' c y off ρ
  | .comp f g, _, _, _, h =>
      ⟨hQ _ _ _ _ h.1, h.2.1, fun hi => ⟨nodesFitB_mono_left Q₁ Q₂ Q' hQ f _ _ _ (h.2.2 hi).1,
        nodesFitB_mono_left Q₁ Q₂ Q' hQ g _ _ _ (h.2.2 hi).2⟩⟩
  | .tensor f g, _, _, _, h =>
      ⟨hQ _ _ _ _ h.1, nodesFitB_mono_left Q₁ Q₂ Q' hQ f _ _ _ h.2.1, nodesFitB_mono_left Q₁ Q₂ Q' hQ g _ _ _ h.2.2⟩
  | .occ _, _, _, _, h => hQ _ _ _ _ h
  | .read _, _, _, _, h => hQ _ _ _ _ h
  | .select _, _, _, _, h => hQ _ _ _ _ h
  | .table _ _ _, _, _, _, h => hQ _ _ _ _ h
  | .identity _, _, _, _, h => hQ _ _ _ _ h
  | .cup _, _, _, _, h => hQ _ _ _ _ h
  | .cap _, _, _, _, h => hQ _ _ _ _ h

/-- **The conditions at the nodes outside the island cores and at the nodes of the cores give the conditions at the
blocks** with a condition at the blocks implied by the condition outside the cores. -/
theorem blocksFit_of_nodesFitB (Q Qb Qo : CExpr S → List (Fin d) → ℕ → H → Prop)
    (hQ : ∀ e y off ρ, Q e y off ρ → Qb e y off ρ) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      NodesFitB outP isIslandC Q Qo c y off ρ → BlocksFit outP carries isIslandC Qb Qo c y off ρ
  | .comp f g, y, off, ρ, h => by
      cases hi : isIslandC (.comp f g) with
      | true =>
          rw [blocksFit_island outP carries isIslandC hi]
          exact h.2.1 hi
      | false =>
          cases ho : occReadNode carries f g with
          | true =>
              rw [blocksFit_occRead outP carries isIslandC hi ho]
              exact hQ _ _ _ _ h.1
          | false =>
              rw [blocksFit_comp outP carries isIslandC hi ho]
              exact ⟨blocksFit_of_nodesFitB Q Qb Qo hQ f _ _ _ (h.2.2 hi).1,
                blocksFit_of_nodesFitB Q Qb Qo hQ g _ _ _ (h.2.2 hi).2⟩
  | .tensor f g, _, _, _, h =>
      ⟨blocksFit_of_nodesFitB Q Qb Qo hQ f _ _ _ h.2.1, blocksFit_of_nodesFitB Q Qb Qo hQ g _ _ _ h.2.2⟩
  | .occ _, _, _, _, h => hQ _ _ _ _ h
  | .read _, _, _, _, h => hQ _ _ _ _ h
  | .select _, _, _, _, h => hQ _ _ _ _ h
  | .table _ _ _, _, _, _, h => hQ _ _ _ _ h
  | .identity _, _, _, _, h => hQ _ _ _ _ h
  | .cup _, _, _, _, h => hQ _ _ _ _ h
  | .cap _, _, _, _, h => hQ _ _ _ _ h

/-- **The tokens of a subterm are at most those of the expression.** -/
theorem tokens_length_le_subAt {c s : CExpr S} {q v q' v' : ℕ} (h : EvenProg.SubAt c q v s q' v') :
    s.tokens.length ≤ c.tokens.length := by
  induction h with
  | refl => exact le_rfl
  | compL _ ih => simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih; omega
  | compR _ ih => simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih; omega
  | tens_l _ ih => simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih; omega
  | tens_r _ ih => simp only [CExpr.tokens, List.length_append, List.length_singleton] at ih; omega

/-- **The letters of a selection in an expression are fewer than its tokens.** -/
theorem select_length_le_subAt {c : CExpr S} {ls : List (Fin n)} {q v q' v' : ℕ}
    (h : EvenProg.SubAt c q v (.select ls) q' v') : ls.length ≤ c.tokens.length := by
  have h' := tokens_length_le_subAt h
  simp only [CExpr.tokens, List.length_cons, List.length_map] at h'
  omega

/-- **The conditions at the blocks hold with the conjunction of two conditions at the blocks**, at the condition at
the nodes of the island cores of the first. -/
theorem blocksFit_and (Qb₁ Qb₂ Qo₁ Qo₂ : CExpr S → List (Fin d) → ℕ → H → Prop) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H),
      BlocksFit outP carries isIslandC Qb₁ Qo₁ c y off ρ → BlocksFit outP carries isIslandC Qb₂ Qo₂ c y off ρ →
        BlocksFit outP carries isIslandC (fun s y off ρ => Qb₁ s y off ρ ∧ Qb₂ s y off ρ) Qo₁ c y off ρ
  | .comp f g, y, off, ρ, h₁, h₂ => by
      cases hi : isIslandC (.comp f g) with
      | true =>
          rw [blocksFit_island outP carries isIslandC hi] at h₁ ⊢
          exact h₁
      | false =>
          cases ho : occReadNode carries f g with
          | true =>
              rw [blocksFit_occRead outP carries isIslandC hi ho] at h₁ h₂ ⊢
              exact ⟨h₁, h₂⟩
          | false =>
              rw [blocksFit_comp outP carries isIslandC hi ho] at h₁ h₂ ⊢
              exact ⟨blocksFit_and Qb₁ Qb₂ Qo₁ Qo₂ f _ _ _ h₁.1 h₂.1, blocksFit_and Qb₁ Qb₂ Qo₁ Qo₂ g _ _ _ h₁.2 h₂.2⟩
  | .tensor f g, _, _, _, h₁, h₂ =>
      ⟨blocksFit_and Qb₁ Qb₂ Qo₁ Qo₂ f _ _ _ h₁.1 h₂.1, blocksFit_and Qb₁ Qb₂ Qo₁ Qo₂ g _ _ _ h₁.2 h₂.2⟩
  | .occ _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .read _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .select _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .table _ _ _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .identity _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .cup _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩
  | .cap _, _, _, _, h₁, h₂ => ⟨h₁, h₂⟩

/-- **Moving the addresses to ports carrying their words keeps the caps outside the island cores off the rails.** -/
theorem capsOffRailsC_mapAddr {closeL : ℕ → Bool} {ws ws' : WordProgram} (rail : Letter → Bool)
    (f : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr S, c.PortsMoved ws ws' f →
      CExpr.CapsOffRailsC (SymPlGH.Evaluation.Odd.Record.isIslandC closeL) ws rail c →
      CExpr.CapsOffRailsC (SymPlGH.Evaluation.Odd.Record.isIslandC closeL) ws' rail (c.mapAddr f)
  | .comp a b, hP, h => by
      rcases h with h | ⟨ha, hb⟩
      · left
        cases a <;> simp_all [CExpr.mapAddr, SymPlGH.Evaluation.Odd.Record.isIslandC]
      · exact Or.inr ⟨capsOffRailsC_mapAddr rail f a hP.1 ha, capsOffRailsC_mapAddr rail f b hP.2 hb⟩
  | .tensor a b, hP, h => ⟨capsOffRailsC_mapAddr rail f a hP.1 h.1, capsOffRailsC_mapAddr rail f b hP.2 h.2⟩
  | .cap q, hP, h => fun a ha => h a (hP ▸ ha)
  | .table _ _ _, _, _ => trivial
  | .occ _, _, _ => trivial
  | .read _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .select _, _, _ => trivial

/-- **Over the expansion with unread rail caps a word node whose caps close words off the rails has its expansion over
the datum.** -/
theorem expandVars_datumExpansionAt_of_capOff {L : ExactFieldPresentation} {R : RecordDatum L}
    (lo : Letter → Fin R.letters) (hdual : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
    (table : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)
    {c : CExpr R.signature} (hw : IsWordNode c) (hc : ∀ q, c = .cap q → ∀ a ∈ portWordAt ws q, rail a = false) :
    CExpr.expandVars (datumExpansionAt lo hdual rail table) ws c =
      CExpr.expandVars (datumExpansion lo hdual table) ws c := by
  by_cases hcap : ∃ q, c = .cap q
  · obtain ⟨q, rfl⟩ := hcap
    have hr := railWord_eq_false_of_forall (hc q rfl)
    simp only [CExpr.expandVars, datumExpansionAt, datumExpansion, wordCapAt_of_not_railWord hr]
  · exact expandVars_datumExpansionAt_of_ne_cap lo hdual rail table ws hw (fun q h => hcap ⟨q, h⟩)

/-- **An oracle fitting an expression fits every word node at its offset**, read as a condition at every node: at a
word node the oracle value at the offset of the node satisfies the condition of the oracle. -/
theorem nodesFit_oracleFits {L : ExactFieldPresentation} {R : RecordDatum L} {wp : CExpr S → List ℕ} {A : SelAlg R}
    {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop} :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), OracleFits wp A O Q c off →
      NodesFit outP (fun s _ off _ => IsWordNode s → Q s (O off)) c y off ρ
  | .comp f g, _, _, _, h => ⟨fun hw => hw.elim, nodesFit_oracleFits f _ _ _ h.1, nodesFit_oracleFits g _ _ _ h.2⟩
  | .tensor f g, _, _, _, h => ⟨fun hw => hw.elim, nodesFit_oracleFits f _ _ _ h.1, nodesFit_oracleFits g _ _ _ h.2⟩
  | .table _ _ _, _, _, _, h => fun _ => h.2
  | .identity _, _, _, _, h => fun _ => h.2
  | .cup _, _, _, _, h => fun _ => h.2
  | .cap _, _, _, _, h => fun _ => h.2
  | .occ _, _, _, _, _ => fun hw => hw.elim
  | .read _, _, _, _, _ => fun hw => hw.elim
  | .select _, _, _, _, _ => fun hw => hw.elim

end SymPlGH.Record.Direct
