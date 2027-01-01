module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFields
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle

/-!
# The labellings of the nodes of the walk

Lemma 14.36 (in its proof the supports are read at the independent readings of the node),
Lemma 14.34 (the labelling of a tuple), read in the labelled frame of Lemma 13.27.

At a node of the walk a family of labellings of its expansion is consistent and agrees with the codes of the node and
the turns of the oracle on the domain, its legs commuting with the operation (`RowVisit.Labelled`). Such a family at
the root restricts along the walk to the nodes reached from it (`rowVisits_labelled`): the labels of a composite and
of a tensor product are those of their arms with the label of the node, consistency and the agreements split at the
arms (`agrees_arms`, `forall₂_split`), and so do the legs (`LiftedLetters.commutingLegs_comp_iff`,
`LiftedLetters.commutingLegs_tensor_iff`), the left arm of a tensor product at the left lift of the output of the
right arm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {readers : Fin n → ℕ} {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (op : Fin q → Fin q → Fin q → Fin q) (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram)
  (wp : CExpr S → List ℕ) (Asel : SelAlg R) {N : ℕ} (O : (Fin N → Fin q) → ℕ → Asel.Sel)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : (Fin N → Fin q) → LiftSelAlg n readers R.Perms H mv) (D : (Fin N → Fin q) → Prop)

variable (laws) in
/-- **A labelled node** (Section 12): the expansion of a node with a family of labellings consistent at its lift
and agreeing with its codes and the turns of the oracle at its word coordinates on the domain, the family having a
property `P`. -/
def NodeLabelled (P : H → ∀ {u v : List (Fin n)} (e : Expr S u v),
      ((Fin N → Fin q) → Expr.Labels R.Perms readers e) → Prop) (ρ : H) (c : CExpr S)
    (y : (Fin N → Fin q) → List (Fin d)) (off : ℕ) : Prop :=
  ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps) ∧
    ∃ ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers E.2.2,
      (∀ z, D z → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ E.2.2 (ℓ z) ∧
        Agrees code hrL E.2.2 (ℓ z) ps (y z) ∧
        Agrees code hrL E.2.2 (ℓ z) (wordCoords ws X wp c) (oracleTurns hr Asel (O z) c off)) ∧
      P ρ E.2.2 ℓ

variable {P : H → ∀ {u v : List (Fin n)} (e : Expr S u v), ((Fin N → Fin q) → Expr.Labels R.Perms readers e) → Prop}
  {Q : CExpr S → Asel.Sel → Prop}

variable {T mat A act code hr hrL X ws wp Asel O D} in
/-- The turns of the oracle at the word coordinates of the first arm of a node split off those of the node. -/
theorem agrees_turns_left {f g : CExpr S} {u v u' v' : List (Fin n)} {ef : OExpr S u v} {eg : OExpr S u' v'}
    {pf : List ℕ} (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf)) {k : R.Perms} {ℓf : Expr.Labels R.Perms readers ef}
    {ℓg : Expr.Labels R.Perms readers eg} {z : Fin N → Fin q} {off : ℕ}
    (hfz : OracleFits wp Asel (O z) Q f off)
    (hτ : List.Forall₂
      (fun p t => (code k :: (Expr.encode code hrL ef ℓf ++ Expr.encode code hrL eg ℓg))[p]? = some t)
      ((wordCoords ws X wp f).map (· + 1) ++ (wordCoords ws X wp g).map (· + (1 + Expr.arity ef)))
      (oracleTurns hr Asel (O z) f off ++ oracleTurns hr Asel (O z) g (off + nWord f))) :
    Agrees code hrL ef ℓf (wordCoords ws X wp f) (oracleTurns hr Asel (O z) f off) ∧
      Agrees code hrL eg ℓg (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (off + nWord f)) := by
  have hwf := wordCoords_lt ws hwb f hf
  have hτ' := hτ
  rw [← Expr.length_encode code hrL ef ℓf] at hτ'
  have hs := forall₂_split (fun p hp => by rw [Expr.length_encode]; exact hwf p hp) hτ'
  have hlen : (oracleTurns hr Asel (O z) f off).length = (wordCoords ws X wp f).length := by
    rw [length_oracleTurns hr f off hfz, length_wordCoords]
  rw [← hlen, List.take_left' rfl, List.drop_left' rfl] at hs
  exact hs

variable {T mat A act code hr hrL X ws wp Asel O D} in
/-- **A labelled composite has labelled arms** (Lemma 14.34), when the oracle fits it on the domain and the property of
the family passes to the arms. -/
theorem NodeLabelled.comp
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hPc : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
      (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.comp f g)),
      P ρ (Expr.comp f g) ℓ → P ρ f (fun z => (ℓ z).2.1) ∧ P ρ g (fun z => (ℓ z).2.2))
    {ρ : H} {f g : CExpr S} {y : (Fin N → Fin q) → List (Fin d)} {off : ℕ}
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) Q (.comp f g) off)
    (h : NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D P ρ (.comp f g) y off) :
    NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D P ρ f (fun z => (y z).take (nVars f)) off ∧
      NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D P ρ g (fun z => (y z).drop (nVars f))
        (off + nWord f) := by
  obtain ⟨E, ps, hE, ℓ, hl, hP⟩ := h
  obtain ⟨u, w₁, w₂, ef, eg, pf, pg, hf, hg, rfl, rfl⟩ := expandVars_comp_inv hE
  have hnf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  have hbf : ∀ p ∈ pf, p < Expr.arity ef := (CExpr.expandVars_spec X ws f hf).2
  have hsplit : ∀ z, D z → Agrees code hrL ef (ℓ z).2.1 pf ((y z).take (nVars f)) ∧
      Agrees code hrL eg (ℓ z).2.2 pg ((y z).drop (nVars f)) ∧
      Agrees code hrL ef (ℓ z).2.1 (wordCoords ws X wp f) (oracleTurns hr Asel (O z) f off) ∧
      Agrees code hrL eg (ℓ z).2.2 (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (off + nWord f)) := by
    intro z hz
    obtain ⟨-, hyz, hτz⟩ := hl z hz
    rw [hnf]
    unfold Agrees at hτz
    rw [wordCoords, arityC_eq ws hf] at hτz
    exact ⟨(agrees_arms code hrL hbf hyz).1, (agrees_arms code hrL hbf hyz).2,
      agrees_turns_left hwb hf (hfit z hz).1 hτz⟩
  exact ⟨⟨_, pf, hf, fun z => (ℓ z).2.1, fun z hz => ⟨((hl z hz).1).1, (hsplit z hz).1, (hsplit z hz).2.2.1⟩,
      (hPc _ ef eg ℓ hP).1⟩,
    ⟨_, pg, hg, fun z => (ℓ z).2.2, fun z hz => ⟨((hl z hz).1).2.1, (hsplit z hz).2.1, (hsplit z hz).2.2.2⟩,
      (hPc _ ef eg ℓ hP).2⟩⟩

variable {T mat A act code hr hrL X ws wp Asel O D} (outP : CExpr S → H) in
/-- **A labelled tensor product has labelled arms** (Lemma 14.34), the first at the left lift of the
output of the second,
when the oracle fits it on the domain and the property of the family passes to the arms. -/
theorem NodeLabelled.tensor
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm T.σ E.2.1)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hPt : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
      (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.tensor f g)),
      P ρ (Expr.tensor f g) ℓ → P (leftLift T.σ v' ρ) f (fun z => (ℓ z).2.1) ∧ P ρ g (fun z => (ℓ z).2.2))
    {ρ : H} {f g : CExpr S} {y : (Fin N → Fin q) → List (Fin d)} {off : ℕ}
    (hfit : ∀ z, D z → OracleFits wp Asel (O z) Q (.tensor f g) off)
    (h : NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D P ρ (.tensor f g) y off) :
    NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D P (permLift (outP g) ρ) f
        (fun z => (y z).take (nVars f)) off ∧
      NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D P ρ g (fun z => (y z).drop (nVars f))
        (off + nWord f) := by
  obtain ⟨E, ps, hE, ℓ, hl, hP⟩ := h
  obtain ⟨u, w₁, u', w₂, ef, eg, pf, pg, hf, hg, rfl, rfl⟩ := expandVars_tensor_inv hE
  have hnf : nVars f = pf.length := CExpr.length_varKinds X ws f hf
  have hbf : ∀ p ∈ pf, p < Expr.arity ef := (CExpr.expandVars_spec X ws f hf).2
  have hρ : permLift (outP g) ρ = leftLift T.σ w₂ ρ := by rw [houtP g hg, permLift_wordPerm]
  have hsplit : ∀ z, D z → Agrees code hrL ef (ℓ z).2.1 pf ((y z).take (nVars f)) ∧
      Agrees code hrL eg (ℓ z).2.2 pg ((y z).drop (nVars f)) ∧
      Agrees code hrL ef (ℓ z).2.1 (wordCoords ws X wp f) (oracleTurns hr Asel (O z) f off) ∧
      Agrees code hrL eg (ℓ z).2.2 (wordCoords ws X wp g) (oracleTurns hr Asel (O z) g (off + nWord f)) := by
    intro z hz
    obtain ⟨-, hyz, hτz⟩ := hl z hz
    rw [hnf]
    unfold Agrees at hτz
    rw [wordCoords, arityC_eq ws hf] at hτz
    exact ⟨(agrees_arms code hrL hbf hyz).1, (agrees_arms code hrL hbf hyz).2,
      agrees_turns_left hwb hf (hfit z hz).1 hτz⟩
  rw [hρ]
  exact ⟨⟨_, pf, hf, fun z => (ℓ z).2.1, fun z hz => ⟨((hl z hz).1).1, (hsplit z hz).1, (hsplit z hz).2.2.1⟩,
      (hPt _ ef eg ℓ hP).1⟩,
    ⟨_, pg, hg, fun z => (ℓ z).2.2, fun z hz => ⟨((hl z hz).1).2.1, (hsplit z hz).2.1, (hsplit z hz).2.2.2⟩,
      (hPt _ ef eg ℓ hP).2⟩⟩

namespace RowVisit

/-- **A labelled node of the walk** (Section 12): its expansion with a family of labellings consistent at its
lift and agreeing with its codes and the turns of the oracle at its word coordinates on the domain, whose legs commute
with the operation. -/
def Labelled (v : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d) : Prop :=
  NodeLabelled laws T mat A act code hr hrL X ws wp Asel O D
    (fun ρ _ _ e ℓ => T.CommutingLegs CL code hrL mat A op ρ e D ℓ) v.ρ v.node v.y v.off

end RowVisit

variable (inProgram outP : CExpr S → H)
  (HoutL : (z : Fin N → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- **The labellings at the root restrict to every node of the walk** (Lemma 14.36): when the output
permutations are those
of the output words of the expansions, the coordinates of the word nodes are labels of their expansions and the oracle
fits every node on the domain. -/
theorem rowVisits_labelled
    (houtP : ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      outP c = wordPerm T.σ E.2.1)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (v₀ : RowVisit S H (Fin N → Fin q) (fun z => (AL z).Sel) d)
    (hfit : ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v → ∀ z, D z →
      OracleFits wp Asel (O z) Q v.node v.off)
    (h₀ : v₀.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL D) :
    ∀ v, RowVisits code act inProgram outP ws AL HoutL carries island v₀ v →
      v.Labelled T mat A act CL code hr hrL op X ws wp Asel O AL D := by
  have hPc : ∀ (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
      (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.comp f g)),
      T.CommutingLegs CL code hrL mat A op ρ (Expr.comp f g) D ℓ →
        T.CommutingLegs CL code hrL mat A op ρ f D (fun z => (ℓ z).2.1) ∧
          T.CommutingLegs CL code hrL mat A op ρ g D (fun z => (ℓ z).2.2) :=
    fun ρ _ _ _ f g ℓ h => (T.commutingLegs_comp_iff CL code hrL mat A op D ρ f g ℓ).mp h
  have hPt : ∀ (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
      (ℓ : (Fin N → Fin q) → Expr.Labels R.Perms readers (Expr.tensor f g)),
      T.CommutingLegs CL code hrL mat A op ρ (Expr.tensor f g) D ℓ →
        T.CommutingLegs CL code hrL mat A op (leftLift T.σ v' ρ) f D (fun z => (ℓ z).2.1) ∧
          T.CommutingLegs CL code hrL mat A op ρ g D (fun z => (ℓ z).2.2) :=
    fun ρ _ _ _ _ f g ℓ h => (T.commutingLegs_tensor_iff CL code hrL mat A op D ρ f g ℓ).mp h
  intro v hv
  induction hv with
  | root => exact h₀
  | @compL v f g hv' hc _ ih =>
      have hfz := fun z hz => hfit v hv' z hz
      unfold RowVisit.Labelled at ih
      rw [hc] at ih hfz
      exact (NodeLabelled.comp hwb hPc hfz ih).1
  | @compR v f g hv' hc _ ih =>
      have hfz := fun z hz => hfit v hv' z hz
      unfold RowVisit.Labelled at ih
      rw [hc] at ih hfz
      exact (NodeLabelled.comp hwb hPc hfz ih).2
  | @tensorL v f g hv' hc ih =>
      have hfz := fun z hz => hfit v hv' z hz
      unfold RowVisit.Labelled at ih
      rw [hc] at ih hfz
      exact (NodeLabelled.tensor outP houtP hwb hPt hfz ih).1
  | @tensorR v f g hv' hc ih =>
      have hfz := fun z hz => hfit v hv' z hz
      unfold RowVisit.Labelled at ih
      rw [hc] at ih hfz
      exact (NodeLabelled.tensor outP houtP hwb hPt hfz ih).2

end Labels

end SymPlGH.Evaluation.Odd.Record
