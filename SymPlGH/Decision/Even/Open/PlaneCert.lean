module

public import SymPlGH.Decision.Even.Open.EndCert
public import SymPlGH.Decision.Even.CertContain
public import SymPlGH.Decision.Even.Open.OpenLaws
public import SymPlGH.Even.Direct.EntranceVacuumCoupons

/-!
# The plane maps of an even certificate and the containment from the open reduction

Theorem 42.1 (every region gives an allowed map from the ordered contour word to the unit by planar
composition) and Section 42 (the coordinate cups of the old letters). At a passing certificate the
readings of generated states
of the slot model on words of letters, the letters read as the remainders of the piece roles, are plane maps
(`planeOf`): the letters of positive dimension are the table letters, read with their dimensions, and their coordinate
cups are generated (`certLetterCups`). An open reduction over plane maps read by generated maps gives the moves of the
even branch (`evenMoves_of_reductions`, at these region maps `evenMoves_of_openReduction`): the conjugate of every end
term is an end term of the joint frame (`isEndTerm_of_endTerm`), and conjugation commutes with the finite sums and the
mixed replicas, the conjugate of the table read as the conjugate in `ℚ(ζ_h)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset SymPlGH.Decision.Replica SymPlGH.TwoSorted
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-! ### The coordinate cups -/

section Cups

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {R : Cert.EvenRoles} {Q : Cert.PRoles} {B : Cert.BankRoles} {C : Cert.CpnRoles} {Gr : Cert.GRoles}
  (remF : Letter → (evenAug s lay).Rem)
  (hrem : ∀ a : Letter, a.1 < R.letters.length → (remF a).val = Q.rem a)
  (hlt : ∀ a : Letter, a.1 < R.letters.length → Q.rem a < s.nrem)
  (hdim : ∀ a : Letter, a.1 < R.letters.length → s.dim (Q.rem a) = R.dim a.1)
  (hD : Dt.Matches) (hl : M.ListedChecksAt Dt) (ht : Cert.TrivFlat M.r) (hn : s.nsym = 0) (hk : s.kdim = 1)
  (hOG : Cert.OGLaws s lay R Q B C Gr A)

include hrem hlt hdim hD hl ht hn hk hOG in
/-- **The coordinate cups of the letters are generated** at a certificate (Section 42). -/
theorem certLetterCups : LetterCups M.R M.D (fun a => .inr (remF a)) R.dim Dt.G M.r := by
  intro a
  obtain ⟨J, ⟨g, hg, hJ⟩, hv⟩ := certCup remF hrem hlt hdim hD hl ht hn hk hOG a
  refine ⟨g, hg, fun x y hxy => ?_⟩
  obtain ⟨x', l', e, hx, hl'⟩ := valid_cons_split hxy
  obtain ⟨y', e', hy⟩ := valid_single hl'
  cases e
  cases e'
  rw [← hJ [x, y] [] hxy List.Forall₂.nil, hv x y hx hy]

end Cups

/-! ### The plane maps of a certificate -/

section Plane

variable {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}

/-- **The plane maps of an even certificate**: the readings of generated states of the slot model on words of letters,
the letters read as the remainders of the piece roles. -/
def planeOf (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    PlaneMaps (Cert.rolesOf s).dim ℂ :=
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hPc := Cert.pcLaws_of_moreP (Cert.evenValid_moreP_of_moreG hvG) hlits hex
  have hlt : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → (Cert.pRolesOf s).rem a < s.nrem :=
    fun a ha' => (hPc.rem a.1 ha' a.2).1
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  genStatePlane (G := (Shape.slotModel ha).slotDt.G) ht
    (cert_letter_sizes (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) (fun a ha' => certRemF_val (hlt a ha'))
      (fun a ha' => (hPc.rem a.1 ha' a.2).2) ht hok.nsym hok.kdim)
    (certLetterCups (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) (fun a ha' => certRemF_val (hlt a ha')) hlt
      (fun a ha' => (hPc.rem a.1 ha' a.2).2) hD hl ht hok.nsym hok.kdim (Cert.ogLaws_of_moreG hvG hlits hex))

/-- The members of the plane maps of a certificate are the readings of generated states. -/
theorem planeOf_mem (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    (planeOf hv hlits hex ha hD hl hs hok hpos).mem =
      GenState (Shape.slotModel ha).R (Shape.slotModel ha).D (Shape.slotModel ha).r
        (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
        (Shape.slotModel ha).slotDt.G := rfl

/-- **The old normal form on the plane maps of a certificate** (for Theorem 42.1, the collection
rule): the disks read by
the white moves have their normal form. -/
theorem oldNF_planeOf (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    OldNF (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).dim (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).q
      (kitOf s (Cert.layOf s) A (Cert.rolesOf s)).pass (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A)) (planeOf hv hlits hex ha hD hl hs hok hpos).mem
      (RGenMap (Shape.slotModel ha).R (Shape.slotModel ha).D (Shape.slotModel ha).d (Shape.slotModel ha).r
        (fun a => .inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)) (Cert.rolesOf s).dim
        (Shape.slotModel ha).slotDt.G) :=
  oldNF_of_moreQ hv hlits hex ha hD hl hs hok hpos

/-- **The vacua pass the opposite strand** at a certificate (Theorem 42.1, test 4). -/
theorem vacOpposite_cert (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) :
    VacOpposite (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (certBank (Cert.bankRolesOf s))
      (certVac (Cert.bankRolesOf s) ((evenAug s (Cert.layOf s)).mat A)) := by
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP
    (Cert.evenValid_moreP_of_moreG (Cert.evenValid_moreG_of_moreQ hv))))
  have hBk := (Cert.bankLaws_of_moreT hvT hlits hex).1
  have hnd := (Cert.complLaws_of_moreQ hv hlits hex).curLetters
  rintro sh M ⟨m, hm, rfl, rfl⟩
  refine IsNaturalState.congr_valid (fun y hy => ?_) (hBk.oppVac m hm)
  obtain ⟨a, rfl, -⟩ := valid_single hy
  show (evenAug s (Cert.layOf s)).mat A m.2.2.1 (Cert.flatOf (Cert.dimsOf (Cert.rolesOf s).dim [m.2.1]) [a]) 0 = _
  rw [flatOf_single, certVac_of_mem hnd _ hm]
  rfl

end Plane

/-! ### The moves from the open reduction -/

/-- An entry of a list sum of matrices is the sum of the entries. -/
theorem list_sum_matrix_apply {X Y : Type} (l : List (Matrix X Y ℂ)) (x : X) (y : Y) :
    l.sum x y = (l.map fun T => T x y).sum := by
  induction l with
  | nil => rfl
  | cons T l ih => simp only [List.sum_cons, Matrix.add_apply, ih, List.map_cons]

/-- The conjugate of a list sum is the sum of the conjugates. -/
theorem star_list_sum (l : List ℂ) : star l.sum = (l.map star).sum := by
  induction l with
  | nil => simp
  | cons z l ih => simp only [List.sum_cons, star_add, ih, List.map_cons]

/-- **The moves from open reductions over plane maps read by generated maps** (Theorem 42.1: the certified space
contains the conjugates
of the wanted tables): at a passing certificate, when for every model of the certificate an open reduction of every
neutral table runs over plane maps whose states are read by generated maps on the words of letters, each table letter
read as the word of its remainder, the conjugated end terms are end terms of the joint frame and give the moves of the
even branch, with the conjugate tables in `ℚ(ζ_h)` (`h` the tag period, prime to `3`). -/
theorem evenMoves_of_reductions {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hok : Cert.LayOK s (Cert.layOf s))
    (hq : (Cert.layOf s).q ^ 4 = (Cert.layOf s).kd (Cert.layOf s).mk)
    {entryPeriod : ℕ} {Pr : Presentation (Cert.layOf s).q (Cert.layOf s).q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) (h3 : Nat.Coprime 3 Cy.tagPeriod)
    (hred : ∀ (A : ℕ → FM) {L : List ℝ} (_hlits : (evenAug s (Cert.layOf s)).Lits L A)
      (_hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
      (_hD : (Shape.slotModel ha).slotDt.Matches)
      (_hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
      (_hs : ScalarRef (evenAug s (Cert.layOf s)) A)
      (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
      (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
      (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d),
      ∃ (ow : Letter → Spaces.Word ((evenAug s (Cert.layOf s)).Sym ⊕ (evenAug s (Cert.layOf s)).Rem))
        (S : PlaneMaps (Cert.rolesOf s).dim ℂ),
        (∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → ∀ o : (evenAug s (Cert.layOf s)).Rem,
          o.val = (Cert.pRolesOf s).rem a → ow a = wordRem s (Cert.layOf s) o) ∧
        (∀ w g, S.mem w g → LGenState (Shape.slotModel ha) (Shape.slotModel ha).slotDt (Cert.rolesOf s).dim ow w g) ∧
        OpenReduction (kitL s (Cert.layOf s) A (Cert.rolesOf s)) S Cy sortedLam
          (Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
            (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq)) :
    Cert.EvenMoves s (Cert.layOf s) hok hq Cy := by
  intro A L hlits hex ha hD hl hs h hP hE
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hvP := Cert.evenValid_moreP_of_moreG hvG
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV (Cert.evenValid_moreV_of_moreP hvP))
  have hPc := Cert.pcLaws_of_moreP hvP hlits hex
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  have hB : Cert.BlocksGenerated (Shape.slotModel ha).slotDt :=
    Cert.blocksGenerated_of (s := evenAug s (Cert.layOf s)) (M := Shape.slotModel ha) hok.nsym hD
      ((blocksGenB_evenAug s (Cert.layOf s)).trans (Cert.blocksGenB_of_moreT hvT hex))
  have hRok := rolesOK_decLetters (rolesOK_of_moreT hvT hex)
  obtain ⟨ow, S, hrem, hS, e, he⟩ := hred A hlits hex ha hD hl hs h hP hE
  refine ⟨(starRingEnd ℂ).comp e, fun f hf => ?_⟩
  obtain ⟨g, κ, hκ, hg, c₀, hc₀, terms, hterms⟩ := he f hf
  let σ := Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
    (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq
  refine ⟨fun z => cycConj Cy.tagPeriod (g z), star κ, star_ne_zero.2 hκ, fun z => ?_, star c₀, star_ne_zero.2 hc₀,
    terms.map fun t => Matrix.of fun x y =>
    star (t.value (kitL s (Cert.layOf s) A (Cert.rolesOf s))
      (((Cert.numOf (Shape.slotModel ha) _ h hP hE (Cert.layOf s)).pn
        (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok)).idx (σ x))
      (((Cert.numOf (Shape.slotModel ha) _ h hP hE (Cert.layOf s)).pn
        (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok)).idx (σ y))), fun τ hτ => ?_, ?_⟩
  · show (starRingEnd ℂ) (e (f z)) = star κ * ((cycConj Cy.tagPeriod (g z) : cycField Cy.tagPeriod) : ℂ)
    rw [hg z, map_mul, coe_cycConj Cy.tag_period_positive]
    rfl
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hτ
    exact isEndTerm_of_endTerm ht hB hPc σ hrem hRok hS t
  · funext w
    have e1 : ∀ T : Matrix (Fin 4 → Fin (Cert.layOf s).q) (Fin 4 → Fin (Cert.layOf s).q) ℂ,
        zipL 4 T w = T (fun i => (w i).1) (fun i => (w i).2) := fun T => rfl
    have h1 := congrFun hterms w
    rw [e1, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := congrArg star h1
    rw [star_list_sum, List.map_map, star_mul', star_mixedReplica Cy.tag_period_positive (sortedLam_coprime h3)]
      at h2
    rw [e1, list_sum_matrix_apply, List.map_map, Pi.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ h2
    rfl

/-- **The containment from the open reduction** (Theorem 42.1): at a passing certificate with remainders, an open
reduction of every neutral table with the region maps of the certificate, read on the replica colours of the marks,
gives the moves of the even branch. -/
theorem evenMoves_of_openReduction {c : SheetCode} {cc : Option CycCode} {s : Shape}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hok : Cert.LayOK s (Cert.layOf s))
    (hq : (Cert.layOf s).q ^ 4 = (Cert.layOf s).kd (Cert.layOf s).mk) (hpos : 0 < s.nrem)
    {entryPeriod : ℕ} {Pr : Presentation (Cert.layOf s).q (Cert.layOf s).q} {Rp : ResiduePalette Pr}
    {Dp : FramedProductData Pr Rp} (Cy : FramedCyclicPresentation Dp entryPeriod) (h3 : Nat.Coprime 3 Cy.tagPeriod)
    (hred : ∀ (A : ℕ → FM) {L : List ℝ} (hlits : (evenAug s (Cert.layOf s)).Lits L A)
      (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
      (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
      (hs : ScalarRef (evenAug s (Cert.layOf s)) A)
      (h : EvenFlat (Shape.slotModel ha).r (Shape.slotModel ha).R (Shape.slotModel ha).D)
      (hP : (Shape.slotModel ha).slotDt.P.Unitary (Shape.slotModel ha).d)
      (hE : (Shape.slotModel ha).slotDt.E.Isometric (Shape.slotModel ha).d),
      OpenReduction (kitL s (Cert.layOf s) A (Cert.rolesOf s)) (planeOf hv hlits hex ha hD hl hs hok hpos) Cy
        sortedLam
        (Cert.markEquiv (Shape.slotModel ha) _ h hP hE (Cert.layOf s)
          (Cert.mkOf (Shape.slotModel ha) _ h hP hE hok) hq)) :
    Cert.EvenMoves s (Cert.layOf s) hok hq Cy := by
  refine evenMoves_of_reductions hv hok hq Cy h3 fun A L hlits hex ha hD hl hs h hP hE => ?_
  have hPc := Cert.pcLaws_of_moreP (Cert.evenValid_moreP_of_moreG (Cert.evenValid_moreG_of_moreQ hv)) hlits hex
  refine ⟨fun a => .letter (.inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)),
    planeOf hv hlits hex ha hD hl hs hok hpos, fun a ha' o ho => ?_, fun _ _ hm => GenState.lgen hm,
    hred A hlits hex ha hD hl hs h hP hE⟩
  exact congrArg (fun o => Spaces.Word.letter (Sum.inr o))
    (Fin.ext ((certRemF_val (hPc.rem a.1 ha' a.2).1).trans ho.symm))

end SymPlGH.Decision.Even.Open
