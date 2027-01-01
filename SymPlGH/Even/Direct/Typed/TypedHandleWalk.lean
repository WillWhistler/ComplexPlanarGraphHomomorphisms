module

public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.Route.RouteLeafWalk
public import SymPlGH.Even.Direct.CapsOffRailsC
public import SymPlGH.Even.Direct.Route.RouteNodeIntervals
public import SymPlGH.Even.Direct.Route.RouteLiftPremises

/-!
# The word handle at the typed datum under a condition of the walk

Lemmas 13.25, 14.34 and 14.37.

The word handle at the typed datum represents the typed images of the word nodes where the oracle values have their
typed letters and shapes and the inputs of the read caps and transports are their oracle words moved back by the
twist (`TypedHandleRepOn` at `TurnLettersT ∧ OracleShapeT` and `InputCT`, `memoHOS_rep_out_on`). The walk reaches a
word node under a condition `CC` of its frame, on the input moved by the label at the left lift of its input. The
handle represents the typed images at the word nodes reached by the walk, read on these moved inputs
(`typedHandleRepOn_walk`), when at every word node the walk reaches:

* a word node other than a cap has an oracle value with its typed letters and shape, at the shape where a table entry
  is not a strip (`OracleShapeT` at the test `fun _ => false`);
* a table entry is a transport (`TDLeafOK`), so that the shape of the oracle value at the test of the labels other
  than the transport label holds;
* a read cap has an oracle value of the shape of a cap list spelling the typed word of its port at its left lift;
  its typed letters are then those of the cap list (`letters_den_capSegs`), the reading reading the typed letters;
* the input moved at the left lift is the oracle word moved back by the twist (`InputCT` at the label `1`).

The shape of the oracle values at the read caps off the rails, at the right lift and the offset of every node
(`CapShapeQ`), holds at every node of an expression when it holds at the word nodes from the root at an oracle agreeing
with the oracle at the offsets of the word nodes (`nodesFit_capShapeQ`, by `nodesFit_wordNodes`); conditions at every
node join conditions at the nodes outside and inside the island cores (`nodesFit_conj`, `nodesFitB_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {H : Type} [Group H]
  {TL : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx TL.dim (R₀.signature.output k)) (WordIdx TL.dim (R₀.signature.input k)) L.K}
  {I : TL.CouponImage mat} {lo₀ : Letter → Fin R₀.letters} {hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)}
  {tl : Letter → H → Letter} {table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))}
  {ws : WordProgram} {lo' : Letter → Fin R.letters} {P' : DecoProgram} {D' : DecoReading R}
  {T : EvenTables M hsize Λ val} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {trLabel : ℕ} {d : ℕ} {hr : ∀ a, R.readerCount a ≤ d} {code : R.Perms ↪ Fin d} {W : WordLines M}
  {Or Ir : ℕ → DecoSel R R.Perms}
  {HO : CExpr R₀.signature → H → ℕ → R.Perms → (decoAlg P' D').Sel → Fin M.blocks → T.Entry}

/-- At a transport the shape of an oracle value with no strips is its shape at the test of the labels other than
the transport label. -/
theorem oracleShapeT_ne_trLabel {c : CExpr R₀.signature} {ρ : H} {off : ℕ} {σt : DecoSel R R.Perms}
    (hL : TDLeafOK trLabel c)
    (h : OracleShapeT TL lo₀ tl ws P' trLabel (fun _ => false) Ir c ρ off σt) :
    OracleShapeT TL lo₀ tl ws P' trLabel (fun l => decide (l ≠ trLabel)) Ir c ρ off σt := by
  cases c with
  | table l s t =>
      have hl : l = trLabel := hL
      exact ⟨by simp [hl], h.2⟩
  | _ => exact h

/-- A word of no rail letters is no rail word. -/
alias railWord_eq_false_of_off := SymPlGH.Record.Direct.railWord_eq_false_of_forall

/-- **The word handle at the typed datum represents the typed images of the word nodes reached by the walk**
(Lemmas 13.25, 14.34 and 14.37), read on the inputs moved by the labels at the left lifts of
their input words (`mv`), at the condition `CC` of the frames of the walk: from the representation where the oracle
values have their typed letters and shapes and the inputs of the read caps and transports are their oracle words
moved back by the twist, when at every word node the walk reaches the oracle value of a word node other than a cap
has its typed letters and its shape with no strips (`hQ`), a table entry is a transport (`hL`), the oracle value of a
read cap off the rails has its shape (`hcap`), the caps it reaches are off the rails (`hnr`), the moved input is the
oracle word of a read cap or transport (`hin`), and the reading
reads the typed letters (`hDlo`). -/
theorem typedHandleRepOn_walk {Sel : Type}
    (CC : CExpr R₀.signature → List (Fin d) → ℕ → H → R.Perms → H → Sel → Prop)
    (mv : R.Perms → H → Sel → DecoSel R R.Perms) (inProgram : CExpr R₀.signature → H)
    (hrep : TypedHandleRepOn laws TL I lo₀ hd₀ table₀ ws P' D' T couponOut hr code W Or
      (fun c ρ off => TurnLettersT TL lo₀ tl ws lo' P' D' c ρ (Or off) ∧
        OracleShapeT TL lo₀ tl ws P' trLabel (fun l => decide (l ≠ trLabel)) Ir c ρ off (Or off))
      (fun c _ off h σ => InputCT P' D' trLabel Or Ir c off h σ) HO)
    (hDlo : ∀ x, D'.lo x = lo' x)
    (hQ : ∀ c y off ρ h s σ, IsWordNode c → CC c y off ρ h s σ → (∀ q, c ≠ .cap q) →
      TurnLettersT TL lo₀ tl ws lo' P' D' c ρ (Or off) ∧
        OracleShapeT TL lo₀ tl ws P' trLabel (fun _ => false) Ir c ρ off (Or off))
    (hL : ∀ c y off ρ h s σ, IsWordNode c → CC c y off ρ h s σ → TDLeafOK trLabel c)
    (rail : Letter → Bool)
    (hnr : ∀ q y off ρ h s σ, CC (.cap q) y off ρ h s σ → ∀ a ∈ portWordAt ws q, rail a = false)
    (hcap : ∀ q y off ρ h s σ, CC (.cap q) y off ρ h s σ → railWord rail (portWordAt ws q) = false →
      OracleShapeT TL lo₀ tl ws P' trLabel (fun _ => false) Ir (.cap q) ρ off (Or off))
    (hin : ∀ c y off ρ h s σ, IsWordNode c → CC c y off ρ h s σ →
      InputCT P' D' trLabel Or Ir c off 1 (mv h (permLift (inProgram c) ρ) σ)) :
    TypedHandleRepOn laws TL I lo₀ hd₀ table₀ ws P' D' T couponOut hr code W Or
      (fun c ρ off => IsWordNode c ∧ ∃ y h s σ, CC c y off ρ h s σ)
      (fun c ρ off g τ => IsWordNode c ∧ ∃ y h s σ, CC c y off ρ h s σ ∧ g = 1 ∧ τ = mv h (permLift (inProgram c) ρ) σ)
      HO := by
  intro c hw E ps hE ρ hU ℓ hc hl off hq hwa h σ su hσ hC eu sv ev col hsv
  obtain ⟨-, y, h₁, s₁, σ₁, hcc⟩ := hq
  obtain ⟨-, y₂, h₂, s₂, σ₂, hcc₂, rfl, rfl⟩ := hC
  have hQc : TurnLettersT TL lo₀ tl ws lo' P' D' c ρ (Or off) ∧
      OracleShapeT TL lo₀ tl ws P' trLabel (fun l => decide (l ≠ trLabel)) Ir c ρ off (Or off) := by
    by_cases hnc : ∀ q, c ≠ .cap q
    · obtain ⟨hlet, hsh⟩ := hQ c y off ρ h₁ s₁ σ₁ hw hcc hnc
      exact ⟨hlet, oracleShapeT_ne_trLabel (hL c y off ρ h₁ s₁ σ₁ hw hcc) hsh⟩
    · push Not at hnc
      obtain ⟨q, rfl⟩ := hnc
      have hsh := hcap q y off ρ h₁ s₁ σ₁ hcc (railWord_eq_false_of_off (hnr q y off ρ h₁ s₁ σ₁ hcc))
      refine ⟨?_, hsh⟩
      obtain ⟨ks, hks, hseg⟩ := hsh
      show SelWord.letters (DecoSel.den P' D' (Or off)) = _
      rw [hks, letters_den_capSegs, hseg]
      exact List.map_congr_left fun x _ => hDlo x
  exact hrep c hw hE ρ hU ℓ hc hl off hQc hwa 1 _ su hσ (hin c y₂ off ρ h₂ s₂ σ₂ hw hcc₂) eu sv ev col hsv

end Walk

/-! ## Conditions at every node -/

section Fit

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (outP : CExpr S → H)

/-- A condition at every node gives every weaker condition at every node. -/
theorem nodesFit_weaken {Q Q' : CExpr S → List (Fin d) → ℕ → H → Prop} (hQ : ∀ s y off ρ, Q s y off ρ → Q' s y off ρ) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Q c y off ρ → NodesFit outP Q' c y off ρ
  | .comp f g, _, _, _, h => ⟨hQ _ _ _ _ h.1, nodesFit_weaken hQ f _ _ _ h.2.1, nodesFit_weaken hQ g _ _ _ h.2.2⟩
  | .tensor f g, _, _, _, h => ⟨hQ _ _ _ _ h.1, nodesFit_weaken hQ f _ _ _ h.2.1, nodesFit_weaken hQ g _ _ _ h.2.2⟩
  | .occ _, _, _, _, h => hQ _ _ _ _ h
  | .read _, _, _, _, h => hQ _ _ _ _ h
  | .select _, _, _, _, h => hQ _ _ _ _ h
  | .table _ _ _, _, _, _, h => hQ _ _ _ _ h
  | .identity _, _, _, _, h => hQ _ _ _ _ h
  | .cup _, _, _, _, h => hQ _ _ _ _ h
  | .cap _, _, _, _, h => hQ _ _ _ _ h

/-- Two conditions at every node give their conjunction at every node. -/
theorem nodesFit_conj {Q R : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFit outP Q c y off ρ → NodesFit outP R c y off ρ →
      NodesFit outP (fun s y off ρ => Q s y off ρ ∧ R s y off ρ) c y off ρ
  | .comp f g, _, _, _, h, h' =>
      ⟨⟨h.1, h'.1⟩, nodesFit_conj f _ _ _ h.2.1 h'.2.1, nodesFit_conj g _ _ _ h.2.2 h'.2.2⟩
  | .tensor f g, _, _, _, h, h' =>
      ⟨⟨h.1, h'.1⟩, nodesFit_conj f _ _ _ h.2.1 h'.2.1, nodesFit_conj g _ _ _ h.2.2 h'.2.2⟩
  | .occ _, _, _, _, h, h' => ⟨h, h'⟩
  | .read _, _, _, _, h, h' => ⟨h, h'⟩
  | .select _, _, _, _, h, h' => ⟨h, h'⟩
  | .table _ _ _, _, _, _, h, h' => ⟨h, h'⟩
  | .identity _, _, _, _, h, h' => ⟨h, h'⟩
  | .cup _, _, _, _, h, h' => ⟨h, h'⟩
  | .cap _, _, _, _, h, h' => ⟨h, h'⟩

variable (isIslandC : CExpr S → Bool)

/-- **A condition at every node joins the conditions outside and inside the island cores.** -/
theorem nodesFitB_conj {Q Q' R : CExpr S → List (Fin d) → ℕ → H → Prop} :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H), NodesFitB outP isIslandC Q Q' c y off ρ →
      NodesFit outP R c y off ρ →
      NodesFitB outP isIslandC (fun s y off ρ => Q s y off ρ ∧ R s y off ρ)
        (fun s y off ρ => Q' s y off ρ ∧ R s y off ρ) c y off ρ
  | .comp f g, _, _, _, h, h' =>
      ⟨⟨h.1, h'.1⟩, fun hi => nodesFit_conj outP _ _ _ _ (h.2.1 hi) h',
        fun hi => ⟨nodesFitB_conj f _ _ _ (h.2.2 hi).1 h'.2.1, nodesFitB_conj g _ _ _ (h.2.2 hi).2 h'.2.2⟩⟩
  | .tensor f g, _, _, _, h, h' =>
      ⟨⟨h.1, h'.1⟩, nodesFitB_conj f _ _ _ h.2.1 h'.2.1, nodesFitB_conj g _ _ _ h.2.2 h'.2.2⟩
  | .occ _, _, _, _, h, h' => ⟨h, h'⟩
  | .read _, _, _, _, h, h' => ⟨h, h'⟩
  | .select _, _, _, _, h, h' => ⟨h, h'⟩
  | .table _ _ _, _, _, _, h, h' => ⟨h, h'⟩
  | .identity _, _, _, _, h, h' => ⟨h, h'⟩
  | .cup _, _, _, _, h, h' => ⟨h, h'⟩
  | .cap _, _, _, _, h, h' => ⟨h, h'⟩

end Fit

/-! ## The shapes of the oracle values at the read caps off the rails -/

section Caps

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H]
  (TL : LiftedLetters R R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- A condition at every word node gives a condition holding at the word nodes at the offsets of the expression. -/
alias wordNodesFit_imp_offsets := SymPlGH.Record.Direct.WordNodesFit.imp_lt

variable (lo₀ : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (P' : DecoProgram) (trLabel : ℕ)
  (rail : Letter → Bool)

/-- **The shape of the oracle value at a read cap off the rails** (Lemmas 14.34 and 14.37), at the right lift and
the offset of a node: the value is a cap list spelling the typed word of the port at its left lift. -/
def CapShapeQ {d : ℕ} (Or Ir : ℕ → DecoSel R R.Perms) (s : CExpr R₀.signature) (_y : List (Fin d)) (off : ℕ)
    (ρ : H) : Prop :=
  ∀ q, s = .cap q → railWord rail (portWordAt ws q) = false →
    OracleShapeT TL lo₀ tl ws P' trLabel (fun _ => false) Ir (.cap q) ρ off (Or off)

variable {hd₀ : ∀ a, lo₀ (dualLetter a) = R₀.dual (lo₀ a)}
  {table₀ : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo₀) (v.map lo₀))} {lo' : Letter → Fin R.letters}
  {D' : DecoReading R}

/-- **The oracle values at the read caps off the rails have their shapes at every node** (Lemmas 14.34 and 14.37):
when the oracle values `O'` have the typed letters and the shapes of the oracle values at every word node from the
root, the read caps off the rails included (`wordNodesFit_turnLettersT_oracleShapeT` at the caps off the rails), and
`Or` agrees with `O'` at the offsets of the word nodes, `CapShapeQ` holds (the shape at a read cap reads no input
oracle) at every node (`nodesFit_wordNodes`). -/
theorem nodesFit_capShapeQ {d : ℕ} (Or Ir O' : ℕ → DecoSel R R.Perms) {Ir' : ℕ → DecoSel R R.Perms}
    (c : CExpr R₀.signature) (y : List (Fin d))
    (hO : WordNodesFit TL (datumExpansionAt lo₀ hd₀ rail table₀) ws (fun ρ J off =>
      (∀ q, J = .cap q → railWord rail (portWordAt ws q) = false) →
        TurnLettersT TL lo₀ tl ws lo' P' D' J ρ (O' off) ∧
          OracleShapeT TL lo₀ tl ws P' trLabel (fun _ => false) Ir' J ρ off (O' off)) 1 c 0)
    (hOr : ∀ k, k < nWord c → Or k = O' k) :
    NodesFit (EvenProg.outPC TL (datumExpansionAt lo₀ hd₀ rail table₀) ws)
      (CapShapeQ TL ws lo₀ tl P' trLabel rail Or Ir) c y 0 1 := by
  have hw : WordNodesFit TL (datumExpansionAt lo₀ hd₀ rail table₀) ws (fun ρ J off => ∀ q, J = .cap q →
      railWord rail (portWordAt ws q) = false →
        OracleShapeT TL lo₀ tl ws P' trLabel (fun _ => false) Ir (.cap q) ρ off (Or off)) 1 c 0 := by
    refine wordNodesFit_imp_offsets TL _ ws 1 c 0 (fun ρ J k _ hk h q hq hr => ?_) hO
    subst hq
    have h' := (h (fun q' hq' => by cases hq'; exact hr)).2
    rw [hOr k (by omega)]
    exact h'
  have h := nodesFit_wordNodes TL lo₀ hd₀ rail table₀ ws c y 0 1 (nodesFit_true _ c y 0 1) hw
  exact nodesFit_weaken _ (fun s _ off ρ h' q hs hr => h'.2 (by subst hs; trivial) q hs hr) c y 0 1 h

end Caps

end SymPlGH.Record.Direct
