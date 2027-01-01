module

public import SymPlGH.Decision.Compile.Bal.Graded.GradAll

/-!
# The memberships of the answer tests read blocks of the bent normal forms

Section 44 (at equal grade the space of `f` with `L_Y f L_X^*` admissible, for any chosen complete reductions,
using the embeddings of the input objects into sums of mixed words) with Theorem 44.4 (for each pair at the
new input letters, at equal grade, the strings are reduced by the same procedure and the comparison maps are
listed at the outputs, taking every block when there are sums), completeness direction.

* `noS`: the scalars of the flat presentation of the presented object of a word of input letters; every presenting
  form of the word reads a summand with its scalar (`allRd_noJ`);
* `ansBend`: the bent conjugate of the normal form of a map between two words of input letters by two complete
  reductions ending at one string;
* `rd_ansMems`: at equal irreducible strings of the first-rule procedure, every membership of the answer test of a
  map read by a form reads the block of `ansBend` between two summands of the flat presentations, with their scalars.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

namespace GradAll

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj GradRd

universe u v

-- The arrows of a category are read through `Category.toCategoryStruct`, as in the files of the forms.
attribute [-instance] CategoryTheory.catToReflQuiver

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- **The scalars of the flat presentation of the presented object of a word of input letters**: the square roots of
the weights of the summands of `A_Z`, then the scalars of the right-nested wrap of the rest along the string of the
first letter. -/
def noS (gc : GradedChecks (d := d) G) (gi : GradedInputs G gc) :
    (es : List gi.ι) → (flatNobj gc gi es).ι → ℝ
  | [], _ => 1
  | [e], q => Real.sqrt ((gi.A e).w q)
  | e :: e' :: es, q =>
    Real.sqrt ((gi.A e).w (q : (gi.A e).ι × (flatW gc.ltr (gi.v e) (flatNobj gc gi (e' :: es)).obj).ι).1) *
      fwS gc.ltr (flatNobj gc gi (e' :: es)).obj (noS gc gi (e' :: es)) (gi.v e)
        (q : (gi.A e).ι × (flatW gc.ltr (gi.v e) (flatNobj gc gi (e' :: es)).obj).ι).2

/-- **The bent conjugate of the normal form of a map between two words of input letters** by two complete
reductions ending at one string (Section 44). -/
def ansBend {gc : GradedChecks (d := d) G} {gi : GradedInputs G gc} {es es' : List gi.ι}
    (PM : SPath gc.Φ (nstr gc gi (inWord gc gi es))) (PL : SPath gc.Φ (nstr gc gi (inWord gc gi es')))
    (hl : PL.last = PM.last) (φ : mreal gc gi (inWord gc gi es) ⟶ mreal gc gi (inWord gc gi es')) :
    (nobj gc gi (inWord gc gi es)).X ⊗ (PM.obj gc.Rs).X ⟶
      ((nobj gc gi (inWord gc gi es')).X ⊗ (PL.obj gc.Rs).X) ⊗
        ((Spaces.Graded.strS gc.ltr PM.last).V ⊗ (Spaces.Graded.strS gc.ltr PM.last).Vb) :=
  (Spaces.Graded.strS gc.ltr PM.last).bend
    (conjLM (A := nobj gc gi (inWord gc gi es)) (B := nobj gc gi (inWord gc gi es')) gc.Rs PL PM hl rfl
      (nform gc gi φ))

section Ans

variable {S : Submonoid ℝ} {r : FlatCat d} {mat : ℕ → FM} {rows cols : ℕ → ℕ} {V : LTab} {N : ℕ}
  {lc : Λ ⊕ κ → ℕ} {lets : List GLetC} {Wl : List WrapC} {fac : List ℕ} {rules : List RulC} {ans : List AnsC}
  {gc : GradedChecks (d := d) G} {gi : GradedInputs G gc} {ze : gi.ι → ℕ}
  (H : LetRd S r mat rows cols V N lc lets Wl gc.ltr) (HA : LetAll r mat rows cols lc lets Wl gc.ltr)
  (HI : InRd S r mat rows cols V N lets fac ans gi ze)
  (HIA : ∀ z, AllRd r mat rows cols (presJ (entOf ans (ze z)).2.2.1) (gi.A z) fun u => Real.sqrt ((gi.A z).w u))

local notation "Rd" => Reads r mat rows cols

include H HA HI HIA in
/-- **Every presenting form of a word of input letters reads a summand** of the flat presentation of its presented
object, with its scalar. -/
theorem allRd_noJ : ∀ es : List gi.ι,
    AllRd r mat rows cols (noJ V lets Wl fac ans (es.map ze)) (flatNobj gc gi es).obj (noS gc gi es)
  | [] => AllRd.unit H.tab
  | [e] => HIA e
  | e :: e' :: es => by
    have ih := allRd_noJ (e' :: es)
    obtain ⟨-, g2⟩ := HI.ol_nobj H (e' :: es) (List.cons_ne_nil _ _)
    have hW := LetAll.allRd_wrS H HA (flatNobj gc gi (e' :: es)).obj g2 ih (gi.v e)
    rw [HI.v_codes e] at hW
    exact AllRd.pairs H.tab (HIA e) hW (fun _ => H.word.good_real H.tab.unit _)
      (fun _ => H.word.good_real H.tab.unit _)

include H HA HI HIA in
/-- **Every membership of the answer test of a map reads a block of its bent normal form**
(Section 44 and Theorem 44.4):
at equal irreducible strings of the first-rule procedure, with its complete reductions, every membership of
the answer test of a map read by a form reads the block of the bent conjugate of the normal form of the map between
two summands of the flat presentations, with their scalars. -/
theorem rd_ansMems (HR : RuleRd S r mat rows cols V N lets fac rules gc.Rs)
    (HB : RuleAll r mat rows cols rules gc.Rs) {es es' : List gi.ι} (hX : es ≠ []) (hY : es' ≠ []) {f : TM}
    {φ : mreal gc gi (inWord gc gi es) ⟶ mreal gc gi (inWord gc gi es')} (hφ : Rd f φ)
    (PM : SPath gc.Φ (nstr gc gi (inWord gc gi es))) (PL : SPath gc.Φ (nstr gc gi (inWord gc gi es')))
    (hPM : codesOf PM = (reducePath fac ((nstr gc gi (inWord gc gi es)).map (cl gc.Φ))).1)
    (hPL : codesOf PL = (reducePath fac ((nstr gc gi (inWord gc gi es')).map (cl gc.Φ))).1)
    (hPMe : (reducePath fac ((nstr gc gi (inWord gc gi es)).map (cl gc.Φ))).2 = PM.last.map (cl gc.Φ))
    (hPLe : (reducePath fac ((nstr gc gi (inWord gc gi es')).map (cl gc.Φ))).2 = PL.last.map (cl gc.Φ))
    (hl : PL.last = PM.last) :
    ∀ m ∈ (ansTestOf V lets Wl rules fac ans (es.map ze) (es'.map ze) f).1, ∃ qa qb,
      Rd m (memMap (A := (flatNobj gc gi es).obj.tensor (flatPath gc.Rs PM).obj)
        (B := ((flatNobj gc gi es').obj.tensor (flatPath gc.Rs PL).obj).tensor (flatPv gc.ltr PM.last).obj)
        (fun p => noS gc gi es p.1 * pathS gc.Rs PM p.2)
        (fun p => noS gc gi es' p.1.1 * pathS gc.Rs PL p.1.2 * pvS gc.ltr PM.last p.2)
        (ansBend PM PL hl φ) qa qb) := by
  have ex := HI.nstr_inWord es
  have ey := HI.nstr_inWord es'
  have hxy : (reducePath fac ((nstr gc gi (inWord gc gi es)).map (cl gc.Φ))).2 =
      (reducePath fac ((nstr gc gi (inWord gc gi es')).map (cl gc.Φ))).2 := by
    rw [hPMe, hPLe, hl]
  intro m hm
  unfold ansTestOf at hm
  rw [← ex, ← ey] at hm
  rw [ite_eq_left hxy] at hm
  simp only [] at hm
  rw [hPMe, ← hPM, ← hPL] at hm
  -- the readings of the forms
  obtain ⟨L1, -, L3⟩ := HR.rd_pathT H PL
  obtain ⟨M1, -, M3⟩ := HR.rd_pathT H PM
  obtain ⟨oX, gX⟩ := HI.ol_nobj H es hX
  obtain ⟨oY, gY⟩ := HI.ol_nobj H es' hY
  have gM := HR.good_obj H PM
  have gL := HR.good_obj H PL
  have hnf := Reads.tcomp (Reads.tadj (HI.rd_nmapT H es hX)) (Reads.tcomp hφ (HI.rd_nmapT H es' hY))
  have hc := HR.rd_conjT H PL PM hl rfl gX gY oX oY hnf
  have oA : r.ol ((nobj gc gi (inWord gc gi es)).X ⊗ (PM.obj gc.Rs).X) =
      noL V lets fac ans (es.map ze) ++
        (pathT V lets Wl rules fac (codesOf PM) ((nstr gc gi (inWord gc gi es)).map (cl gc.Φ))).2.2 := by
    rw [r.ol_tensor, oX, M3]
  have hb := H.rd_bendT PM.last (gX.tensor gM) (gY.tensor gL) oA hc
  have hA := AllRd.pairs H.tab (allRd_noJ H HA HI HIA es) (RuleAll.allRd_path H HA HR HB PM)
    (fun _ => H.word.good_real H.tab.unit _) (fun _ => H.word.good_real H.tab.unit _)
  have hB := AllRd.pairs H.tab (AllRd.pairs H.tab (allRd_noJ H HA HI HIA es') (RuleAll.allRd_path H HA HR HB PL)
    (fun _ => H.word.good_real H.tab.unit _) (fun _ => H.word.good_real H.tab.unit _))
    (LetAll.allRd_pvT H HA PM.last) (fun _ => H.word.good_real H.tab.unit _)
    (fun _ => H.word.good_real H.tab.unit _)
  exact rd_memsOf hA hB hb m hm

end Ans

end GradAll

end SymPlGH.Decision.Compile.Bal.Graded
