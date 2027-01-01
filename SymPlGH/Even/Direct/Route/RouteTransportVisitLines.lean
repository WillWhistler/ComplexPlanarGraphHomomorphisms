module

public import SymPlGH.Even.Direct.Route.RouteBentDeco
public import SymPlGH.Even.Direct.Route.RouteTransportUnitary
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteTDTransportFamily

/-!
# The premises of the direction of the bent strip at a transport visit of the route

Section 14, Lemmas 14.34, 14.32, 14.36 and 14.37 in the case of a string passing a node, read at the lifts of the
route (Lemmas 14.24 and 14.37).

At a transport node of the decorated program, the node `(i, fb)` spells the travelling word followed by the current
(`pw_snoc_of_transportNodeT`), so its selected word has one letter more than the travelling word: its travelling
part has the length of the travelling word (`transportVisit_take_length`), the selected output, the selected letter
of the bounded read followed by the travelling part, has the slots of the travelling part after its first letter
(`transportVisit_tail_slots`), and the letters of the selected output are lines when the currents and the letters
of the travelling word before every current are (`transportVisit_lines`, the letters being those of the transport,
`letters_out_den_route`).

At the route the line letters are the typed letters of the old letters (`routeTD_isLine_iff`), and the currents are
bank letters, which are old: so the letters before every state of the old letters and of their duals, and the
currents of the states, are lines (`routeTD_isLine_stateLo`, `routeTD_stateLoT_isLine`, `routeTD_stateLoT_far_isLine`,
`routeTD_stateCl_isLine`). The letter transports of the old letters at the states are natural for every code, have the
code form of the reader square and are coisometries (`routeTD_stateTp_natT`, `routeTD_stateTp_codeT`,
`routeTD_stateTp_unitT`, from `routeTD_stateTp_codeNatural`, `routeTD_stateTp_letterCode`,
`routeTD_stateTp_coisometry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Statement SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

section Fold

variable {n : ℕ} (lo : ℕ → Letter → Fin n) (tr : Letter → ℕ → ℕ)

/-- **Every letter of the word before a current is a letter of the word read at a state.** -/
theorem mem_foldWord : ∀ (Y : Word) (M : ℕ), ∀ a ∈ foldWord lo tr Y M, ∃ y ∈ Y, ∃ M', a = lo M' y
  | [], _, a, ha => by simp at ha
  | y :: Y, M, a, ha => by
      rw [foldWord_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨y, List.mem_cons_self, _, rfl⟩
      · obtain ⟨y', hy', M', rfl⟩ := mem_foldWord Y M a ha
        exact ⟨y', List.mem_cons_of_mem _ hy', M', rfl⟩

end Fold

section Words

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf))
  {C₀ : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C₀)
  (s : Letter → Equiv.Perm V) (hTC : TypedCouponsOf TD s C₀) (f : ℂ → L.K) (conj : L.K →+* L.K)
  {cur : ℕ → Prop} {m₀ : ℕ} (hcs : ∀ m, cur m → s (canonLetter κ.names (m, false)) = 1)
  (hct : ∀ x m, cur m → cur (routeTr κ x m)) (hm₀ : cur m₀) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
  (P' : DecoProgram) (i : ℕ) (fb : Bool) {Q' : Letter → Prop} {E : Σ u v, OExpr (TD.datum f conj).signature u v}
  (Dr : DecoReading (TD.datum f conj))

include hcs hct hm₀ mate in
/-- **The selected word of the node `(i, fb)` of a transport node has one letter more than the travelling word.** -/
theorem transportVisit_length_den
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E) (g : (TD.datum f conj).Perms) :
    (DecoSel.den P' Dr (.ref i g fb)).length = (pw (eraseDecorated P') i (!fb)).dropLast.length + 1 := by
  have hpw := pw_snoc_of_transportNodeT TD H s hTC f conj hcs hct hm₀ mate P' i fb hT
  rw [length_den_ref, ← length_pw_erase (P := P') i (!fb)]
  conv_lhs => rw [hpw]
  simp

include hcs hct hm₀ mate in
/-- **The travelling part of the selected word of a transport node has the length of the travelling word.** -/
theorem transportVisit_take_length
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E) (g : (TD.datum f conj).Perms) :
    ((DecoSel.den P' Dr (.ref i g fb)).take (pw (eraseDecorated P') i (!fb)).dropLast.length).length =
      (pw (eraseDecorated P') i (!fb)).dropLast.length := by
  rw [List.length_take, transportVisit_length_den TD H s hTC f conj hcs hct hm₀ mate P' i fb Dr hT g]
  omega

include hcs hct hm₀ mate in
/-- **The selected output of a transport node has the slots of the travelling part after its first letter**: its tail
is the travelling part of the selected word. -/
theorem transportVisit_tail_slots
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E) (g : (TD.datum f conj).Perms)
    (m : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a)) :
    (m :: (DecoSel.den P' Dr (.ref i g fb)).dropLast).tail.map (fun x => x.2.val) =
      ((DecoSel.den P' Dr (.ref i g fb)).take (pw (eraseDecorated P') i (!fb)).dropLast.length).map
        (fun x => x.2.val) := by
  rw [List.tail_cons, List.dropLast_eq_take, transportVisit_length_den TD H s hTC f conj hcs hct hm₀ mate P' i fb Dr
    hT g, Nat.add_sub_cancel]

include hcs hct hm₀ mate in
/-- **The letters of the selected output of a transport node are lines** when the currents of the states and the
letters of the travelling word before every state are: they are the letters of the transport
(`letters_out_den_route`). -/
theorem transportVisit_lines
    (hT : TransportNodeT TD.lo (TD.lo_dual_datum (f := f) (conj := conj)) P' (stateLoT TD s) (stateCl TD s cur m₀)
      (stateTrT κ s cur m₀) (stateTpT TD H s hTC f conj cur m₀) (stateTpT_input TD H s hTC f conj hcs hm₀)
      (stateTpT_output TD H s hTC f conj hcs hct hm₀) (stateCapG TD s f conj (cur := cur) (m₀ := m₀) mate) Q' i (!fb)
      E)
    (hDlo : ∀ x, Dr.lo x = TD.lo x) (g : (TD.datum f conj).Perms)
    (m : Σ a : Fin (TD.datum f conj).letters, Fin ((TD.datum f conj).readerCount a))
    (hm : m.1 = stateCl TD s cur m₀ (trW (stateTrT κ s cur m₀) (pw (eraseDecorated P') i (!fb)).dropLast
      (lastCur (pw (eraseDecorated P') i (!fb)))))
    {laws : (TD.datum f conj).Laws} {Mo : MoritaLines (TD.datum f conj) laws}
    (hcl : ∀ M, Mo.isLine (stateCl TD s cur m₀ M))
    (hlo : ∀ y ∈ (pw (eraseDecorated P') i (!fb)).dropLast, ∀ M, Mo.isLine (stateLoT TD s M y)) :
    ∀ x ∈ m :: (DecoSel.den P' Dr (.ref i g fb)).dropLast, Mo.isLine x.1 := by
  rintro ⟨a, j⟩ hx
  have h := letters_out_den_route TD H s hTC f conj hcs hct hm₀ mate P' i fb Dr hT hDlo g m hm
  have hmem : a ∈ SelWord.letters (m :: (DecoSel.den P' Dr (.ref i g fb)).dropLast) :=
    List.mem_map_of_mem (f := Sigma.fst) hx
  rw [h] at hmem
  rcases hmem with _ | ⟨_, h1⟩
  · exact hcl _
  · obtain ⟨y, hy, M', e⟩ := mem_foldWord (stateLoT TD s) (stateTrT κ s cur m₀) _ _ _ h1
    show Mo.isLine a
    rw [e]
    exact hlo y hy M'

end Words

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The letter transports of the old letters at the states of the route are natural for every code** (Section 14 and
Lemmas 14.24 and 14.34; `routeTD_stateTp_codeNatural`): the hypothesis `natT` of the direction of the bent strip. -/
theorem routeTD_stateTp_natT : ∀ x : Letter, x.1 ∈ (routeTable X R).oldLetters → ∀ M,
    (routeTD X R).CodeNatural (stateTpIdx (routeTD X R) (routeCouponsAt X R) (tablePerm D DL DR C X.fixed X.finite)
      (routeTypedCouponsOf X R) (RouteCurTD X) (routeM₀ X) x M) :=
  fun x hx M => routeTD_stateTp_codeNatural X R (routeM₀_mem X) x hx M

/-- **The letter transports of the old letters at the states of the route have the code form of the reader square**
(Lemmas 14.24 and 14.34; `routeTD_stateTp_letterCode`): the hypothesis `codeT` of the direction of the bent strip. -/
theorem routeTD_stateTp_codeT : ∀ x : Letter, x.1 ∈ (routeTable X R).oldLetters → ∀ M
    (hin : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (RouteCurTD X) (routeM₀ X) x M)).1.map
        (routeTD X R).lo =
      [stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x,
        stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) M])
    (hout : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (RouteCurTD X) (routeM₀ X) x M)).2.map
        (routeTD X R).lo =
      [stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)
          (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) x M),
        stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x]),
    (routeTD X R).LetterCode (stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x)
      (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) M)
      (stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)
        (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) x M))
      ((routeTD X R).transportMatrix _ hin hout) :=
  fun x hx M hin hout => routeTD_stateTp_letterCode X R (routeM₀_mem X) x hx M hin hout

/-- **The letter transports of the old letters at the states of the route are coisometries** (Section 14;
`routeTD_stateTp_coisometry`): the hypothesis `unitT` of the direction of the bent strip. -/
theorem routeTD_stateTp_unitT : ∀ x : Letter, x.1 ∈ (routeTable X R).oldLetters → ∀ M
    (hin : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (RouteCurTD X) (routeM₀ X) x M)).1.map
        (routeTD X R).lo =
      [stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x,
        stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) M])
    (hout : ((routeTD X R).couponWords (stateTpIdx (routeTD X R) (routeCouponsAt X R)
      (tablePerm D DL DR C X.fixed X.finite) (routeTypedCouponsOf X R) (RouteCurTD X) (routeM₀ X) x M)).2.map
        (routeTD X R).lo =
      [stateCl (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X)
          (stateTr (routeKeyData X R) (tablePerm D DL DR C X.fixed X.finite) (RouteCurTD X) (routeM₀ X) x M),
        stateLo (routeTD X R) (tablePerm D DL DR C X.fixed X.finite) M x]),
    (routeTD X R).transportMatrix _ hin hout * ((routeTD X R).transportMatrix _ hin hout)ᴴ = 1 :=
  fun x hx M hin hout => routeTD_stateTp_coisometry X R (routeM₀_mem X) x hx M hin hout

variable {X R} {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
  {laws : ((routeTD X R).datum f conj).Laws} (ML : MoritaLines ((routeTD X R).datum f conj) laws)
  (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))

include hML in
/-- **The letter before a state of an old letter is a line** (Lemma 14.32): its name is the old letter. -/
theorem routeTD_isLine_stateLo (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (M : ℕ) (y : Letter)
    (hy : y.1 ∈ (routeTable X R).oldLetters) : ML.isLine (stateLo (routeTD X R) s M y) := by
  have hc : (canonLetter (routeKeyData X R).names y).1 = y.1 := canonName_of_mem (routeNames_old X R _ hy)
  unfold stateLo
  rw [hML]
  refine (routeTD_isLine_iff X R _).mpr ?_
  rw [routeTD_name_lo X R s _ (by rw [hc]; exact routeNames_old X R _ hy), hc]
  exact hy

include hML in
/-- **The letter before a state of a typed letter of an old letter is a line**: the hypothesis `hdual` of the
direction of the bent strip at the old letters. -/
theorem routeTD_stateLoT_isLine (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) :
    ∀ a, (∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL a = canonLetter (routeKeyData X R).names x) →
      ∀ M, ML.isLine (stateLoT (routeTD X R) s M a) := by
  rintro a ⟨x, hx, ha⟩ M
  refine routeTD_isLine_stateLo ML hML s M _ ?_
  rw [ha]
  show canonName (routeKeyData X R).names x.1 ∈ (routeTable X R).oldLetters
  rw [canonName_of_mem (routeNames_old X R _ hx)]
  exact hx

include hML in
/-- **The letter before a state of the dual of a typed letter of an old letter is a line**: the hypothesis `hfar` of
the direction of the bent strip at the old letters. -/
theorem routeTD_stateLoT_far_isLine (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (tr : Letter → ℕ → ℕ) :
    ∀ a, (∃ x : Letter, x.1 ∈ (routeTable X R).oldLetters ∧ untypeL a = canonLetter (routeKeyData X R).names x) →
      ∀ M, ML.isLine (stateLoT (routeTD X R) s (tr a M) (dualLetter a)) := by
  rintro a ⟨x, hx, ha⟩ M
  refine routeTD_isLine_stateLo ML hML s _ _ ?_
  show (untypeL a).1 ∈ (routeTable X R).oldLetters
  rw [ha]
  show canonName (routeKeyData X R).names x.1 ∈ (routeTable X R).oldLetters
  rw [canonName_of_mem (routeNames_old X R _ hx)]
  exact hx

include hML in
/-- **The current of a state of the route is a line**: a bank letter, which is old. -/
theorem routeTD_stateCl_isLine (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (M : ℕ) :
    ML.isLine (stateCl (routeTD X R) s (RouteCurTD X) (routeM₀ X) M) := by
  have hcur := cur_stateCur (cur := RouteCurTD X) (routeM₀_mem X) M
  have hold := routeBankLetter_old X R hcur
  have hc : (canonLetter (routeKeyData X R).names (stateCur (RouteCurTD X) (routeM₀ X) M, false)).1 =
      stateCur (RouteCurTD X) (routeM₀ X) M := canonName_of_mem (routeNames_old X R _ hold)
  unfold stateCl
  rw [hML]
  refine (routeTD_isLine_iff X R _).mpr ?_
  rw [routeTD_name_lo X R s _ (by rw [hc]; exact routeNames_old X R _ hold), hc]
  exact hold

end Route

end SymPlGH.Record.Direct
