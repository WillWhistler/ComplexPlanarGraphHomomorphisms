module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrip
public import SymPlGH.Even.Direct.RouteStrip.RouteStripRange
public import SymPlGH.Even.Direct.Lifted.LiftedGateRange
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig

/-!
# The gates of the word subdivisions of the cores of the route

Lemma 14.32 (the local crossing `D` is unitary between these spaces on the selected lines, the gate by Lemma 14.24
and `chi` by Lemma 13.27. So `T_c` is a unitary image of the column `t_b` tensored with a nonzero
map, and the update is linear on
the whole column: no nonzero row cancels), Lemma 14.36 (at a word subdivision), read in the labelled frame of
Section 14.

The gates of the strips of the island cores are read at the matched pairs: a good letter at the leg port of a shore
(`RouteIslandC.StripGood`). The letters of the word of a strip entry with their ports are matched pairs, the port of a
leg being fixed by the gates (`RouteIslandC.goodWord_stripGood`). At a matched pair the gate in the signature with
mirrors has the value of the gate (`typedVal_toMirrors`), the value of the gate at the list `1` in typed coordinates is
the value at the unit of its typed image, and the typed image is the typed strip gate of the pair
(`TypedGateLaws.sigma_typedGate_matched`). So the range condition and the kill of the typed strip gate at the far and
the dual slot of its output give the range condition and the kill of the rows of the gate at every input list
(`RouteIslandC.routeStripGate_facts`), the premise `hB` of `routeCore_strip`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)

section Mirrors

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) (C₀ : EvenDatumCore K' e names dimOf)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)

/-- **An expression of the untyped signature of the route read in the signature with mirrors has its value in typed
coordinates** at every right lift and input list. -/
theorem typedVal_toMirrors (lin ρ : Equiv.Perm R) {u v : List (Fin (2 * names.length))}
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignature C₀ f conj) u v)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E) (h : (C.datum f conj).Perms)
    (s' : Equiv.Perm R) :
    (routeLifted C f conj s).typedVal laws (routeMatM C₀ f conj) A readers hreaders lin ρ
        ((C₀.datum f conj).toMirrors E)
        (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (C.datum f conj).Perms readers (C₀.datum f conj).embedIdx
          (C₀.datum f conj).input_embedIdx (C₀.datum f conj).output_embedIdx E ℓ) h s' =
      (routeLifted C f conj s).typedVal laws (routeMat C₀ f conj) A readers hreaders lin ρ E ℓ h s' := by
  unfold LiftedLetters.typedVal
  rw [routeUnitL_toMirrors C f conj s laws C₀ A readers hreaders ρ E ℓ]

end Mirrors

section GateWords

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters R R₀.letters H}
  {leg : List (Fin R₀.letters) → Prop} {good : Fin R₀.letters → Prop} {lineT : Fin R.letters → Bool}
  {far dualL : Fin R₀.letters → Fin R₀.letters}
  {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
  {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}

/-- **At a matched pair the output word of the gate does not move the lifts**: the leg port does not, and a good letter
is its own far letter with the inverse twist at its dual. -/
theorem TypedGateLaws.wordPerm_gateOut (laws : TypedGateLaws T leg good lineT far dualL nextPort gate)
    {a : Fin R₀.letters} {P : List (Fin R₀.letters)} (hP : leg P) (ha : good a) :
    wordPerm T.σ ([far a] ++ (nextPort a P ++ [dualL a])) = 1 := by
  rw [laws.fix a P hP, laws.far_good a ha, wordPerm_append, wordPerm_append, laws.perm_leg P hP]
  simp [laws.perm_dual a ha]

end GateWords

section Island

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC

variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states)

/-- **The matched pairs of the strips** (Lemma 14.37 at the island cores): a good letter at the leg port of a shore. -/
def StripGood (a : Fin (C.datum f conj).letters) (Q : List (Fin (C.datum f conj).letters)) : Prop :=
  D.good a ∧ D.leg Q ∧ ∃ sh, Q = legW C f conj T sh

/-- **The letters of the word of a strip entry with their ports are matched pairs**: the letters are good, the port is
a leg, every leg is the leg port of a shore, and the gates keep the leg ports. -/
theorem goodWord_stripGood (hleg : ∀ P, D.leg P → ∃ sh, P = legW C f conj T sh) :
    ∀ (W P : List (Fin (C.datum f conj).letters)), (∀ a ∈ W, D.good a) → D.leg P →
      GoodWord D.nextPort D.StripGood W P
  | [], _, _, _ => trivial
  | a :: W, P, hW, hP => by
      refine ⟨⟨hW a (List.mem_cons_self ..), hP, hleg P hP⟩, ?_⟩
      rw [D.gateLaws.fix a P hP]
      exact goodWord_stripGood hleg W P (fun b hb => hW b (List.mem_cons_of_mem _ hb)) hP

/-- At a matched pair the output word of the gate does not move its right lift. -/
theorem leftLift_gateOut {a : Fin (C.datum f conj).letters} {P : List (Fin (C.datum f conj).letters)} (ha : D.good a)
    (hP : D.leg P) (ρ : Equiv.Perm V) :
    leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a P ++ [D.dualL a])) ρ = ρ := by
  have hw : wordPerm (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a P ++ [D.dualL a])) = 1 :=
    D.gateLaws.wordPerm_gateOut hP ha
  show (wordPerm (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a P ++ [D.dualL a])))⁻¹ * ρ = ρ
  rw [hw, inv_one, one_mul]

/-- **The typed far letter of a gate at a matched pair** is the far letter of its typed strip gate. -/
theorem lo_far_gateOut {a : Fin (C.datum f conj).letters} {P : List (Fin (C.datum f conj).letters)} (ha : D.good a)
    (hP : D.leg P) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a P ++ [D.dualL a]))
      ρ) (D.far a) = D.tdFar ((routeLifted TD f conj s).lo ρ a) := by
  rw [D.leftLift_gateOut ha hP ρ, D.gateLaws.far_good a ha]
  exact (D.gateLaws.farOf_lo (ℓ₀T := D.ℓ₀) ha ρ).symm

/-- **The typed dual letter of a gate at a matched pair** is the dual letter of its typed strip gate. -/
theorem lo_dual_gateOut {a : Fin (C.datum f conj).letters} (ha : D.good a) (ρ : Equiv.Perm V) :
    (routeLifted TD f conj s).lo (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ) (D.dualL a) =
      D.tdDual ((routeLifted TD f conj s).lo ρ a) := by
  exact (congrArg (fun l => (routeLifted TD f conj s).lo l (D.dualL a)) (D.gateLaws.leftLift_dual ha ρ)).trans
    (D.gateLaws.dualOf_lo (ℓ₀T := D.ℓ₀) ha ρ).symm

variable {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
  {readers : Fin (2 * κ.names.length) → ℕ}
  {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
  {hsize : ∀ b, 0 < M.size b}

/-- **The range condition and the kill of the gates of the strips at the matched pairs** (Lemma 14.32 at the lifts;
the premise `hB` of `routeCore_strip`): at a matched pair, consistent labels of the gate in the signature with
mirrors and any input list, a probe row supported on the selected words with the far letter at the slot `i` and the
dual letter at the slot `j` is not cancelled by the gate when `i = j`, and is sent to zero by it
when `i ≠ j`. The typed strip gates
satisfy the range condition and the kill at the far and the dual slots of their outputs (`hrange`, `hkill`). -/
theorem routeStripGate_facts {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
    (hTw : TwistLaws (TD.datum f conj) B act) (ML : MultLines M hsize)
    (hrange : ∀ (sh : Bool) (a : Fin (C.datum f conj).letters), D.leg (legW C f conj T sh) → D.good a →
      ∀ (l : Equiv.Perm V) (sf : Fin ((TD.datum f conj).readerCount (D.tdFar ((routeLifted TD f conj s).lo l a))))
        (sd : Fin ((TD.datum f conj).readerCount (D.tdDual ((routeLifted TD f conj s).lo l a)))), sd.val = sf.val →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
          (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l))),
        (TD.datum f conj).ConsistentNode laws
          (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l)) ℓ →
        ∃ Z : Matrix ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim
            ((routeLifted TD f conj s).word (legW C f conj T sh) l))
            ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim
              ([D.tdFar ((routeLifted TD f conj s).lo l a)] ++
                (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++
                  [D.tdDual ((routeLifted TD f conj s).lo l a)]))) L.K,
          (TD.datum f conj).selOn laws ([D.tdFar ((routeLifted TD f conj s).lo l a)] ++
              (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++
                [D.tdDual ((routeLifted TD f conj s).lo l a)]))
            (EndSelP (D.tdFar ((routeLifted TD f conj s).lo l a)) (D.tdDual ((routeLifted TD f conj s).lo l a)) sf sd
              ([D.tdFar ((routeLifted TD f conj s).lo l a)] ++
                (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++
                  [D.tdDual ((routeLifted TD f conj s).lo l a)]))) *
            ((TD.datum f conj).unitOf laws (D.tdGate I ((routeLifted TD f conj s).lo l a)
              ((routeLifted TD f conj s).word (legW C f conj T sh) l)) ℓ * Z) =
          (TD.datum f conj).selOn laws ([D.tdFar ((routeLifted TD f conj s).lo l a)] ++
              (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++
                [D.tdDual ((routeLifted TD f conj s).lo l a)]))
            (EndSelP (D.tdFar ((routeLifted TD f conj s).lo l a)) (D.tdDual ((routeLifted TD f conj s).lo l a)) sf sd
              ([D.tdFar ((routeLifted TD f conj s).lo l a)] ++
                (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++
                  [D.tdDual ((routeLifted TD f conj s).lo l a)]))))
    (hkill : ∀ (sh : Bool) (a : Fin (C.datum f conj).letters), D.leg (legW C f conj T sh) → D.good a →
      ∀ (l : Equiv.Perm V) (sf : Fin ((TD.datum f conj).readerCount (D.tdFar ((routeLifted TD f conj s).lo l a))))
        (sd : Fin ((TD.datum f conj).readerCount (D.tdDual ((routeLifted TD f conj s).lo l a)))), sd.val ≠ sf.val →
      ∀ (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms (TD.datum f conj).readerCount
          (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l))),
        (TD.datum f conj).ConsistentNode laws
          (D.tdGate I ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l)) ℓ →
        (TD.datum f conj).selOn laws ([D.tdFar ((routeLifted TD f conj s).lo l a)] ++
            (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++
              [D.tdDual ((routeLifted TD f conj s).lo l a)]))
          (EndSelP (D.tdFar ((routeLifted TD f conj s).lo l a)) (D.tdDual ((routeLifted TD f conj s).lo l a)) sf sd
            ([D.tdFar ((routeLifted TD f conj s).lo l a)] ++
              (D.tdNext ((routeLifted TD f conj s).lo l a) ((routeLifted TD f conj s).word (legW C f conj T sh) l) ++
                [D.tdDual ((routeLifted TD f conj s).lo l a)]))) *
          (TD.datum f conj).unitOf laws (D.tdGate I ((routeLifted TD f conj s).lo l a)
            ((routeLifted TD f conj s).word (legW C f conj T sh) l)) ℓ = 0) :
    ∀ (ρ : Equiv.Perm V) (a : Fin (2 * κ.names.length)) (Q : List (Fin (2 * κ.names.length))), D.StripGood a Q →
      ∀ (ℓg : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
        ((C.datum f conj).toMirrors (D.gate a Q))),
      (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
        ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg →
      ∀ (lin : Equiv.Perm V) (h : (TD.datum f conj).Perms) (s' : Equiv.Perm V) (i : Fin (readers (D.far a)))
        (j : Fin (readers (D.dualL a))),
      (i.val = j.val → ∀ G : M.PRow,
        (∀ r o q', G ⟨(routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a]))
          (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) ρ), r⟩ o q' ≠ 0 →
          ∃ σ : SelWord (TD.datum f conj), r.1.1 = (routeLifted TD f conj s).selWord readers hreaders [⟨D.far a, i⟩]
            (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) ρ) ++
            (σ ++ (routeLifted TD f conj s).selWord readers hreaders [⟨D.dualL a, j⟩]
              (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ))) →
        M.compP ((routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a]))
          (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) ρ))
          (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers hreaders lin ρ
            ((C.datum f conj).toMirrors (D.gate a Q)) ℓg h s')) G = 0 →
        ∀ r o q', G ⟨(routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a]))
          (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) ρ), r⟩ o q' = 0) ∧
      (i.val ≠ j.val → ∀ G : M.PRow,
        (∀ r o q', G ⟨(routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a]))
          (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) ρ), r⟩ o q' ≠ 0 →
          ∃ σ : SelWord (TD.datum f conj), r.1.1 = (routeLifted TD f conj s).selWord readers hreaders [⟨D.far a, i⟩]
            (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) ρ) ++
            (σ ++ (routeLifted TD f conj s).selWord readers hreaders [⟨D.dualL a, j⟩]
              (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ))) →
        M.compP ((routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a]))
          (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a Q ++ [D.dualL a])) ρ))
          (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers hreaders lin ρ
            ((C.datum f conj).toMirrors (D.gate a Q)) ℓg h s')) G = 0) := by
  intro ρ a Q hgood ℓg hcons lin h s' i j
  obtain ⟨ha, hP, sh, rfl⟩ := hgood
  obtain ⟨ℓ, rfl⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_labelsMap (C.datum f conj).embedIdx
    (C.datum f conj).input_embedIdx (C.datum f conj).output_embedIdx (D.gate a (legW C f conj T sh)) ℓg
  have hcons' := ((routeLifted TD f conj s).cons_mapSig (C.datum f conj).embedIdx (C.datum f conj).input_embedIdx
    (C.datum f conj).output_embedIdx (mat := routeMat C f conj) (mat' := routeMatM C f conj)
    (C.datum f conj).signatureMat_embedIdx B ρ (D.gate a (legW C f conj T sh)) ℓ).mp hcons
  have hU := D.gateLaws.untwisted a (legW C f conj T sh)
  have hcn := (LiftedLetters.liftConsistentNode_iff_typed I laws readers hreaders B hTw.one act
    (RecordDatum.one_act laws hTw) ρ (D.gate a (legW C f conj T sh)) hU ℓ).mp hcons'
  have hval : (routeLifted TD f conj s).typedVal laws (routeMatM C f conj) B readers hreaders lin ρ
      ((C.datum f conj).toMirrors (D.gate a (legW C f conj T sh)))
      (SymPlGH.Evaluation.Odd.Record.Expr.labelsMap (TD.datum f conj).Perms readers (C.datum f conj).embedIdx
        (C.datum f conj).input_embedIdx (C.datum f conj).output_embedIdx (D.gate a (legW C f conj T sh)) ℓ) h s' =
      (routeLifted TD f conj s).typedVal laws (routeMat C f conj) B readers hreaders lin ρ
        (D.gate a (legW C f conj T sh)) ℓ h s' :=
    typedVal_toMirrors TD f conj s laws C B readers hreaders lin ρ (D.gate a (legW C f conj T sh)) ℓ h s'
  obtain ⟨sf, sd, hsf, hsd, hsel⟩ := endSelP_of_eq (D.lo_far_gateOut ha hP ρ) (D.lo_dual_gateOut ha ρ)
    (finCongr (hreaders _ _).symm i) (finCongr (hreaders _ _).symm j)
  have hsig := D.gateLaws.sigma_typedGate_matched (ℓ₀T := D.ℓ₀) I hP ha ρ
  have hGP : ∀ G : M.PRow, (∀ r o q', G ⟨(routeLifted TD f conj s).word
      ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a]))
        (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a])) ρ),
        r⟩ o q' ≠ 0 →
      ∃ σ : SelWord (TD.datum f conj), r.1.1 = (routeLifted TD f conj s).selWord readers hreaders [⟨D.far a, i⟩]
        (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a])) ρ) ++
        (σ ++ (routeLifted TD f conj s).selWord readers hreaders [⟨D.dualL a, j⟩]
          (leftLift (routeLifted TD f conj s).σ [D.dualL a] ρ))) →
      ∀ r o q', G ⟨(routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a]))
        (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a])) ρ),
        r⟩ o q' ≠ 0 →
      EndSelP (D.tdFar ((routeLifted TD f conj s).lo ρ a)) (D.tdDual ((routeLifted TD f conj s).lo ρ a)) sf sd _
        r.1 := by
    intro G hG r o q' hne
    obtain ⟨σ, hσ⟩ := hG r o q' hne
    exact hsel _ r.1 ⟨σ, hσ⟩
  constructor
  · intro hij G hG h0
    have hsd' : sd.val = sf.val := by
      rw [hsd, hsf]
      exact hij.symm
    have hΦ := transfer_sigma (fun u v e => ∀ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms
        (TD.datum f conj).readerCount e, (TD.datum f conj).ConsistentNode laws e ℓ' →
      ∃ Z : Matrix ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim u)
          ((TD.datum f conj).Reg × WordIdx (TD.datum f conj).letterDim v) L.K,
        (TD.datum f conj).selOn laws v (EndSelP (D.tdFar ((routeLifted TD f conj s).lo ρ a))
            (D.tdDual ((routeLifted TD f conj s).lo ρ a)) sf sd v) * ((TD.datum f conj).unitOf laws e ℓ' * Z) =
          (TD.datum f conj).selOn laws v (EndSelP (D.tdFar ((routeLifted TD f conj s).lo ρ a))
            (D.tdDual ((routeLifted TD f conj s).lo ρ a)) sf sd v))
      hsig (hrange sh a hP ha ρ sf sd hsd')
    have hZ := hΦ (LiftedLetters.typedLabel I readers hreaders ρ (D.gate a (legW C f conj T sh)) hU ℓ) hcn
    have h0' : M.compP ((routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a]))
          (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a])) ρ))
        (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMat C f conj) B readers hreaders lin ρ
          (D.gate a (legW C f conj T sh)) ℓ h s')) G = 0 := by
      rw [← hval]
      exact h0
    exact (routeLifted TD f conj s).compProgram_typedVal_eq_zero_of_range ML I hTw ρ (D.gate a (legW C f conj T sh)) hU ℓ
      _ hZ lin h s' G (hGP G hG) h0'
  · intro hij G hG
    have hsd' : sd.val ≠ sf.val := by
      rw [hsd, hsf]
      exact fun e => hij e.symm
    have hΦ := transfer_sigma (fun u v e => ∀ ℓ' : SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms
        (TD.datum f conj).readerCount e, (TD.datum f conj).ConsistentNode laws e ℓ' →
        (TD.datum f conj).selOn laws v (EndSelP (D.tdFar ((routeLifted TD f conj s).lo ρ a))
          (D.tdDual ((routeLifted TD f conj s).lo ρ a)) sf sd v) * (TD.datum f conj).unitOf laws e ℓ' = 0)
      hsig (hkill sh a hP ha ρ sf sd hsd')
    have hK := hΦ (LiftedLetters.typedLabel I readers hreaders ρ (D.gate a (legW C f conj T sh)) hU ℓ) hcn
    have hk : M.compP ((routeLifted TD f conj s).word ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a]))
          (leftLift (routeLifted TD f conj s).σ ([D.far a] ++ (D.nextPort a (legW C f conj T sh) ++ [D.dualL a])) ρ))
        (ML.lmatM ((routeLifted TD f conj s).typedVal laws (routeMat C f conj) B readers hreaders lin ρ
          (D.gate a (legW C f conj T sh)) ℓ h s')) G = 0 :=
      (routeLifted TD f conj s).compProgram_typedVal_eq_zero_of_kill ML I hTw ρ (D.gate a (legW C f conj T sh)) hU ℓ
        _ hK lin h s' G (hGP G hG)
    rw [← hval] at hk
    exact hk

end RouteIslandC

end Island

section IslandRoute

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V] {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf}
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {f : ℂ → L.K} {conj : L.K →+* L.K} {s : Letter → Equiv.Perm V} {laws : (TD.datum f conj).Laws}
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K}
  {M : MoritaLines (TD.datum f conj) laws} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))}
  {T : ReplayTable L.K} {NT : NodeTables (C.datum f conj).signature} {states : Set MacroState}

namespace RouteIslandC


variable (D : RouteIslandC C TD f conj s laws B M rail table T NT states) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  {nodup : κ.names.Nodup} {rotIdx : Bool → Letter → Fin C.coupons}
  {rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)]}
  {rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z]}
  {line : Fin (C.datum f conj).letters → Bool} {ℓ₀' : Fin (C.datum f conj).letters}
  (hgate : ∀ a Q, (⟨_, _, D.gate a Q⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
    ⟨_, _, stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀' a Q⟩)
  (hne : legW C f conj T false ≠ legW C f conj T true)
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hrail : ∀ sh, s (T.L.strand sh, true) = 1)
  (data : ∀ sh z ρ t, TD.SwapGateData t (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ))
    (typedLetter s (T.L.strand sh, true) ρ) (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ))
    (C.couponTable (rotIdx sh z)))
  (hcode : ∀ sh z ρ, TD.LetterCode (TD.lo (typedLetter s (canonLetter κ.names z) (railLineLift s κ.names z ρ)))
    (TD.lo (typedLetter s (T.L.strand sh, true) ρ))
    (TD.lo (typedLetter s (T.L.strand sh, true) (railLineLift s κ.names z ρ)))
    ((railSwapMatrix TD C s (rotIdx sh) (T.L.strand sh, true) z ρ).map L.complexEmbedding))
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (rotTable : ∀ sh, ∀ z : Letter, z.1 ∈ κ.names → ∀ o i, C.couponTable (rotIdx sh z) o i = rotRailEntry T sh z o i)
  (hdim : ∀ a : Letter, a.1 ∈ κ.names → (C.datum f conj).letterDim (loD C f conj a) = T.alphabet.dim a.1)

include hI mate hfT hc hgate hne hA hrail data hcode hf rotTable hdim in
/-- **The identity of the word subdivisions of the cores of the route at the gates of the island cores**
(Lemmas 14.32 and 14.36; the premise `hstrip` of `routeCoreNative`): `routeCore_strip` with the
gates of the strips of the
island cores read in the signature with mirrors at the matched pairs, the range condition and the kill of the gates
being those of the typed strip gates (`tdGate_selOn_range`, `tdGate_selOn_kill`). The letters of the strips are old
letters whose typed letters and their duals are lines. -/
theorem routeCore_strip_island {q : ℕ} (CL : RecordCodeLegs (TD.datum f conj) laws q)
    {act : Equiv.Perm V → (TD.datum f conj).Perms → (TD.datum f conj).Perms}
    {readers : Fin (2 * κ.names.length) → ℕ}
    {hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a}
    {d : ℕ} (code : (TD.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    (K : LoopCaps (TD.datum f conj) laws (routeLifted TD f conj s) (routeSignatureM C f conj) (routeMatM C f conj) B)
    {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)
    {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {d' : ℕ} {S' : CouponSignature (2 * κ.names.length)} {H' : Type}
    [Group H'] {mv : (TD.datum f conj).Perms → H' → TSel readers → TSel readers}
    {N : ℕ} (Wk : CoreWalk (TD.datum f conj) S' H' d' mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
    (ok : H' → Fin M.blocks → Prop) (Dz : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
    (liftOf : H' → Equiv.Perm V)
    (hrow : ∀ b, M.isLine b → ∀ (i : Fin ((TD.datum f conj).readerCount b)) c, ∃ c', 0 < M.mult b i c c')
    (hold : ∀ a, D.good a → (gateLetter C f conj line ℓ₀' a).1 ∈ T.oldLetters)
    (hlineG : ∀ a, D.good a → ∀ ρ, M.isLine (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ)))
    (hlineG' : ∀ a, D.good a → ∀ ρ, M.isLine ((TD.datum f conj).dual
      (TD.lo (routeTypedLetter κ.names s (gateLetter C f conj line ℓ₀' a) ρ))))
    (hTw : TwistLaws (TD.datum f conj) B act)
    (hT : TwistsLetters B (routeLifted TD f conj s) laws)
    (hR : TwistsReaders B (routeLifted TD f conj s) readers hreaders)
    {dual : Fin (2 * κ.names.length) → Fin (2 * κ.names.length)} (hL : (routeLifted TD f conj s).TotalLines M dual)
    (gl : ∀ a Q, SymPlGH.Evaluation.Odd.Record.Expr.Labels (TD.datum f conj).Perms readers
      ((C.datum f conj).toMirrors (D.gate a Q)))
    (couponOutL : Equiv.Perm V → Fin (routeSignatureM C f conj).coupons → (TD.datum f conj).Perms → TSel readers →
      TSel readers)
    (couponLetters : ∀ ρ k g (tu : TSel readers), tu.letters = (routeSignatureM C f conj).input k →
      (couponOutL ρ k g tu).letters = (routeSignatureM C f conj).output k)
    (hgl : ∀ ρ a Q, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim (routeLifted TD f conj s).σ
      ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
      ((C.datum f conj).toMirrors (D.gate a Q)) (gl a Q))
    (hgateU : ∀ ρ a Q ℓg, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg →
      (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
          ((C.datum f conj).toMirrors (D.gate a Q)) ℓg =
        (routeLifted TD f conj s).unitL laws (routeMatM C f conj) B readers hreaders ρ
          ((C.datum f conj).toMirrors (D.gate a Q)) (gl a Q))
    (htop : ∀ ρ a Q ℓg, (TD.datum f conj).LiftConsistentNode laws (routeLifted TD f conj s).dim
      (routeLifted TD f conj s).σ ((routeLifted TD f conj s).passage laws) (routeMatM C f conj) B act readers ρ
        ((C.datum f conj).toMirrors (D.gate a Q)) ℓg →
      SymPlGH.Evaluation.Odd.Record.Expr.top ((C.datum f conj).toMirrors (D.gate a Q)) ℓg = 1)
    (stripLen : CoreVisit.Of Wk → ℕ)
    (hokR : ∀ ρ' c, ok ρ' c ↔ (routeLifted TD f conj s).Reached M (liftOf ρ') c)
    {localL stripL leafL : ℕ → Bool} {carries : Fin S'.coupons → Bool} {u₀ : CoreVisit.Of Wk}
    (rows : ∀ w, CoreReachedE Wk localL stripL leafL carries u₀ w →
      RouteVisitRows TD f conj s laws CL C B act readers hreaders code hr K ML Wk Ev ok Dz op liftOf w)
    (hchildS : ∀ w f₁ g₁, CoreReached Wk leafL carries u₀ w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
        CoreEntryKind localL stripL leafL (stripChildOf Wk w).row.node)
    (hshape : ∀ w f₁ g₁ (hw : CoreReachedE Wk localL stripL leafL carries u₀ w)
      (hc : CoreReachedE Wk localL stripL leafL carries u₀ (stripChildOf Wk w)), w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip →
      RouteStripRows TD f conj s laws CL C B act readers hreaders code hr K ML Wk Ev ok Dz op liftOf D.far
        D.dualL D.nextPort (fun a Q => (C.datum f conj).toMirrors (D.gate a Q)) couponOutL D.StripGood stripLen w
        (rows w hw) (rows _ hc)) :
    ∀ w f₁ g₁, CoreReached Wk leafL carries u₀ w → w.row.node = .comp f₁ g₁ →
      coreKind localL stripL leafL (.comp f₁ g₁) = .strip → ∀ col z,
        CoreVisit.entryNZ Wk Ev ok Dz w col z ↔ Dz z ∧ stripDiag s hreaders Wk liftOf stripLen w z ∧
          ∃ b, stripColMap s hreaders Wk liftOf stripLen w z col = some b ∧
            CoreVisit.entryNZ Wk Ev ok Dz (CoreVisit.stripChild Wk (CoreVisit.armCR Wk w f₁ g₁)) b
              z :=
  routeCore_strip TD f conj s laws CL C B act readers hreaders code hr K ML Wk Ev ok Dz op liftOf hTw hT hR hL
    D.far D.dualL D.nextPort (fun a Q => (C.datum f conj).toMirrors (D.gate a Q)) gl couponOutL couponLetters hgl
    hgateU htop D.StripGood
    (D.routeStripGate_facts hTw ML
      (fun sh a hP ha l sf sd hsd ℓ hcn => D.tdGate_selOn_range hI mate hfT hc hTw.one hgate hne hA hrail data hcode
        hf rotTable hdim ML hrow sh hP ha (hold a ha) (hlineG a ha) (hlineG' a ha) l rfl rfl sf sd hsd ℓ hcn)
      (fun sh _ hP ha l sf sd hsd ℓ hcn => D.tdGate_selOn_kill hI mate hfT hc hTw.one hgate hne hA hrail data hcode
        sh hP ha l rfl rfl sf sd hsd ℓ hcn))
    stripLen hokR rows hchildS hshape

end RouteIslandC

end IslandRoute

end SymPlGH.Record.Direct
