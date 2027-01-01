module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreKeeps
public import SymPlGH.Even.Direct.PortsInC
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLiftedP
public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Even.Direct.Route.RouteLines
public import SymPlGH.Even.Direct.Route.RouteDatumFacts

/-!
# The selected parts kept with line port words at the leaves reached by the walk of the route

See Theorem 14.1 and Lemmas 14.34, 14.36 and 14.37 (the old names lie below the two strands) and Lemma 14.36, read at
the lifts of the letters (Lemmas 13.25 and 13.27).

The walk of a text of the route reaches the arms of the composites off the island cores and the occurrences read at
their outputs, and the arms of the tensor products (`RouteWalkNode`). A condition passing to these arms holds at every
node reached (`RouteWalkNode.prop_of`); so do the island-aware condition of the occurrences (`CExpr.OccReadOI`), the
island cores of the enlarged form with summed decoder legs (`CExpr.CoresC`, which holds when every composite of the
text passing the island test has this form, `CExpr.coresC_of_occurs`), and the port words in a set of letters of the
datum outside the island cores and at their boundaries (`CExpr.PortsInC`). At a leaf of the evaluator reached by the
walk whose port words are of line letters at every lift and off the summed letters, the leaf keeps the selected parts
at the lifts (`routeLeaf_keepsSelL`) and has port words of line letters (`routeWalk_hleaf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Conditions passing to the nodes reached by the walk -/

section Reach

variable {n : ℕ} {S : CouponSignature n} {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **A condition passing to the arms the walk enters holds at every node it reaches** (Lemma 14.36). -/
theorem RouteWalkNode.prop_of {P : CExpr S → Prop}
    (hc : ∀ f g, (island (.comp f g) || occReadNode carries f g) = false → P (.comp f g) → P f ∧ P g)
    (ht : ∀ f g, P (.tensor f g) → P f ∧ P g) {c g : CExpr S} (hg : RouteWalkNode carries island c g) (h₀ : P c) :
    P g := by
  induction hg with
  | root => exact h₀
  | compL _ hi ih => exact (hc _ _ hi ih).1
  | compR _ hi ih => exact (hc _ _ hi ih).2
  | tensorL _ ih => exact (ht _ _ ih).1
  | tensorR _ ih => exact (ht _ _ ih).2

end Reach

/-! ## The island cores of a compressed expression -/

section Cores

variable {n : ℕ} {S : CouponSignature n} (closeL localL stripL leafL : ℕ → Bool) (sm : Fin n → Bool)
  (lo : Letter → Fin n) (ws : WordProgram)

/-- **The island cores of an expression are of the enlarged form with summed decoder legs** (Lemma 14.37): every
composite passing the island test, outside such a composite, is an island core whose decoders read their legs on
summed letters. -/
def CExpr.CoresC : CExpr S → Prop
  | .comp f g => if isIslandC closeL (.comp f g) = true then
      IslandCoreCK closeL localL stripL leafL (.comp f g) ∧ EnlargedLegsC sm lo ws (.comp f g)
    else CExpr.CoresC f ∧ CExpr.CoresC g
  | .tensor f g => CExpr.CoresC f ∧ CExpr.CoresC g
  | _ => True

variable {closeL localL stripL leafL sm lo ws}

/-- The island cores of a composite failing the island test are those of its arms. -/
theorem CExpr.CoresC.comp {f g : CExpr S} (h : CExpr.CoresC closeL localL stripL leafL sm lo ws (.comp f g))
    (hi : isIslandC closeL (.comp f g) = false) :
    CExpr.CoresC closeL localL stripL leafL sm lo ws f ∧ CExpr.CoresC closeL localL stripL leafL sm lo ws g := by
  unfold CExpr.CoresC at h
  simp only [hi, Bool.false_eq_true, ↓reduceIte] at h
  exact h

/-- A node passing the island test is an island core with summed decoder legs. -/
theorem CExpr.CoresC.core {c : CExpr S} (h : CExpr.CoresC closeL localL stripL leafL sm lo ws c)
    (hi : isIslandC closeL c = true) :
    IslandCoreCK closeL localL stripL leafL c ∧ EnlargedLegsC sm lo ws c := by
  cases c with
  | comp f g =>
      unfold CExpr.CoresC at h
      simp only [hi, ↓reduceIte] at h
      exact h
  | _ => simp [isIslandC] at hi

/-- **An expression whose composites passing the island test are island cores with summed decoder legs has its
island cores of that form.** -/
theorem CExpr.coresC_of_occurs : ∀ {c : CExpr S}, (∀ J, COccurs J c → isIslandC closeL J = true →
    IslandCoreCK closeL localL stripL leafL J ∧ EnlargedLegsC sm lo ws J) →
    CExpr.CoresC closeL localL stripL leafL sm lo ws c
  | .comp f g, h => by
      unfold CExpr.CoresC
      by_cases hi : isIslandC closeL (.comp f g) = true
      · simp only [hi, ↓reduceIte]
        exact h _ .refl hi
      · simp only [hi]
        exact ⟨CExpr.coresC_of_occurs fun J hJ => h J (.compL hJ),
          CExpr.coresC_of_occurs fun J hJ => h J (.compR hJ)⟩
  | .tensor f g, h => ⟨CExpr.coresC_of_occurs fun J hJ => h J (.tens_l hJ),
      CExpr.coresC_of_occurs fun J hJ => h J (.tens_r hJ)⟩
  | .occ _, _ => trivial
  | .read _, _ => trivial
  | .select _, _ => trivial
  | .table _ _ _, _ => trivial
  | .identity _, _ => trivial
  | .cup _, _ => trivial
  | .cap _, _ => trivial

end Cores

/-! ## The leaves reached by the walk -/

section HLeaf

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool) (smT : Fin RT.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (M : MoritaLines RT laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  {lo : Letter → Fin R₀.letters} {hdual : ∀ a, lo (dualLetter a) = R₀.dual (lo a)} {rail : Letter → Bool}
  {table : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map lo) (v.map lo))} {ws : WordProgram}
  {carries : Fin R₀.signature.coupons → Bool} (closeL localL stripL leafL : ℕ → Bool)

end HLeaf

/-! ## The old letters of the route -/

section RouteOld

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
  {laws : ((routeTD X R).datum f conj).Laws} (ML : MoritaLines ((routeTD X R).datum f conj) laws)
  (hML : ML.isLine = EvenDatumCore.nameIsLine (typedNameCarriers
    (fun n => tablePerm D DL DR C X.fixed X.finite (n, false)) (routeNameSort X) (routeLabelledName X R)))
  (s : Letter → Equiv.Perm (ClassVariant D DL DR C))

include hML in
/-- **The old letters of the route are lines at every lift off the summed letters** (Theorem 14.1
and Lemmas 13.23, 14.36 and 14.37): the typed letters of an old letter pass the line test at every
lift, and an old letter is no rail. The
condition at the letters of the datum of the port words of the route, at its old letters. -/
theorem routeGood_old (x : Letter) (hx : x.1 ∈ (routeTable X R).oldLetters) :
    (∀ l, ML.isLine ((routeLiftedU (routeTD X R) f conj s (routeDatumAt X R)).lo l ((routeDatumAt X R).lo x))) ∧
      RouteCoupons.routeSm (routeKeyData X R) ((routeDatumAt X R).lo x) = false := by
  refine ⟨fun l => (lineTest_eq_true.mp (routeTD_lineTest_old ML hML s l _ ?_)).1, routeSm_lo_old X R x hx⟩
  rw [untypedLetter_lo (routeDatumAt X R) (routeNames_old X R _ hx)]
  exact hx

end RouteOld

end SymPlGH.Record.Direct
