module

public import SymPlGH.Decision.Compile.Bal.Graded.BrStrand

/-!
# The rules of the string system from their listed checks

See Section 44. The forms `mateT`, `nT` read the mate and the map `N_r(X)` of `RuleD` (`rd_mateT`, `rd_nT`).
A rule entry passing its listed checks (`RuleH`) gives the object `B_r` presented by its listed
presentation, `R` the map with the listed matrix and `κ_r` the positive real of its listed identities
(`BrAll.rules : GRules`), and the witnessed memberships of `ruleNMems`, read through the right-nested wraps and
transported to the wraps of the strands (`flatW_sim`), give the checks (`BrAll.nchecks`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Graded FactorsC PObj

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} {g : GPart}

local notation "Rd" => Reads M.r (s.mat A) s.rows s.cols
local notation "VV" => ltabOf s g

/-! ### The map -/

section N

variable (E : BrEnv M Dt g) (r : RuleD (genWordCat M.d Dt.G)) (Ul U'l : StrandC) (BX : List ℕ) (tR : TM)
  (hU1 : M.r.ol r.U.V = Ul.1) (hU2 : M.r.ol r.U.Vb = Ul.2.1) (hUev : Reads M.r (s.mat A) s.rows s.cols Ul.2.2.2 r.U.ev)
  (hU'1 : M.r.ol r.U'.V = U'l.1) (hU'2 : M.r.ol r.U'.Vb = U'l.2.1)
  (hU'c : Reads M.r (s.mat A) s.rows s.cols U'l.2.2.1 r.U'.c)
  (gU1 : GoodOb M.r (nO s g) r.U.V) (gU2 : GoodOb M.r (nO s g) r.U.Vb)
  (gU'1 : GoodOb M.r (nO s g) r.U'.V) (gU'2 : GoodOb M.r (nO s g) r.U'.Vb)
  (hB : M.r.ol r.B.X = BX) (gB : GoodOb M.r (nO s g) r.B.X) (hR : Reads M.r (s.mat A) s.rows s.cols tR r.R)
include E hU1 hU2 hUev hU'1 hU'2 hU'c gU1 gU2 gU'1 gU'2 hB gB hR

/-- The mate of a rule is read by its listed form. -/
theorem rd_mateT : Rd (mateT VV Ul U'l BX tR) r.mate :=
  GradRd.rd_mateT E.hV r Ul U'l BX tR hU2 hUev hU'1 hU'2 hU'c gU1 gU2 gU'1 gU'2 hB gB hR

/-- The map `N X` of a rule at a good object is read by its listed form. -/
theorem rd_nT {X : M.C} (gX : GoodOb M.r (nO s g) X) {lX : List ℕ} (hX : M.r.ol X = lX) :
    Rd (nT VV Ul U'l BX tR lX) (r.N X) :=
  GradRd.rd_nT E.hV r Ul U'l BX tR hU2 hUev hU'1 hU'2 hU'c gU1 gU2 gU'1 gU'2 hB gB hR gX hX

end N

/-! ### The rules -/

/-- The rule entry of a rule code. -/
def rentry (g : GPart) (rc : RuleC) : RulC := ruleOf g.rules rc

/-- The isometry form of a rule entry with the strands of the two sides of the rule code. -/
def rForm (g : GPart) (s : Shape) (rc : RuleC) : TM :=
  LTab.tslot (strandOf (ltabOf s g) g.lets (rLhs g.fac rc)).1
    ((rentry g rc).2.1.1 ++ (strandOf (ltabOf s g) g.lets (rRhs rc)).1) (rentry g rc).2.2.1

/-- **The listed checks of a rule entry** (Section 44), as facts of the model. -/
structure RuleH (M : Model s A) (g : GPart) (rc : RuleC) : Prop where
  code : (rentry g rc).1 = rc
  pres : PresH M g (rentry g rc).2.1.1 (rentry g rc).2.1.2
  bne : (rentry g rc).2.1.1 ≠ []
  ble : ∀ c ∈ (rentry g rc).2.1.1, c ≤ nO s g
  rdR : ∀ e ∈ rdIds (ltabOf s g) (rForm g s rc).1 (rForm g s rc).2.1 (rentry g rc).2.2.1,
    IdHolds (s.mat A) s.rows s.cols e
  isoR : IdHolds (s.mat A) s.rows s.cols
    (teq (tcomp (rForm g s rc) (tadj (rForm g s rc))) (tsmul (rentry g rc).2.2.2.1 ((ltabOf s g).tid (rForm g s rc).1)))
  invR : IdHolds (s.mat A) s.rows s.cols (invId (rentry g rc).2.2.2.1 (rentry g rc).2.2.2.2)
  nmem : ∀ a ≤ s.dims.length, ∀ m ∈ memsOf
      (pairsT (ltabOf s g) (wrS (ltabOf s g) g.lets g.wraps (rLhs g.fac rc) [(ltabOf s g).tid [a]])
        (presJ (rentry g rc).2.1))
      (pairsT (ltabOf s g) (presJ (rentry g rc).2.1)
        (wrS (ltabOf s g) g.lets g.wraps (rRhs rc) [(ltabOf s g).tid [a]]))
      (nT (ltabOf s g) (strandOf (ltabOf s g) g.lets (rLhs g.fac rc)) (strandOf (ltabOf s g) g.lets (rRhs rc))
        (rentry g rc).2.1.1 (rForm g s rc) [a]), witnessed s g m = true

/-- **The passing grading data in a model**: the facts of the model, the factors with the factor list of
the grading part, and passing letter and rule entries. -/
structure BrAll (M : Model s A) (Dt : M.WData) (g : GPart) where
  E : BrEnv M Dt g
  Φ : Factors
  HL : ∀ a : GLetter Φ.n, LetH M g (letIdx g.lets (cl Φ a))
  hΦ : FactorsC.fac Φ = g.fac
  HR : ∀ r : Rule Φ.n, r.Legal Φ → RuleH M g (cr Φ r)

namespace BrAll

variable (Z : BrAll M Dt g)

/-- The grading letters. -/
abbrev ltr : GLetter Z.Φ.n → GLetS (d := M.d) Dt.G := ltrOf Z.E Z.Φ Z.HL

/-- The left-hand side of the coded rule is the coded left-hand side of the rule. -/
theorem lhs_codes (r : Rule Z.Φ.n) : rLhs g.fac (cr Z.Φ r) = (r.lhs Z.Φ).map (cl Z.Φ) := by
  rw [← Z.hΦ]; exact rLhs_cr Z.Φ r

/-- The right side of the coded rule is the code list of the right side of the rule. -/
theorem rhs_codes (r : Rule Z.Φ.n) : rRhs (cr Z.Φ r) = r.rhs.map (cl Z.Φ) := rRhs_cr Z.Φ r

/-- The object `B_r` of a legal rule, presented by its listed presentation. -/
def ruleB (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) : PObj (genWordCat M.d Dt.G) :=
  (presL Z.E (good_obL (Z.HR r h).bne (Z.HR r h).ble) (ol_obL M _ (Z.HR r h).bne) (Z.HR r h).pres).obj

/-- The object `B_r` of every legal rule is good. -/
theorem ruleB_good (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) : GoodOb M.r (nO s g) (Z.ruleB r h).X :=
  good_obL (Z.HR r h).bne (Z.HR r h).ble

/-- The letter list of the object `B_r` of a legal rule is the one listed in the rule entry. -/
theorem ruleB_ol (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) :
    M.r.ol (Z.ruleB r h).X = (rentry g (cr Z.Φ r)).2.1.1 :=
  ol_obL M _ (Z.HR r h).bne

/-- Every summand map of the presentation of `B_r` is read by one of the listed forms. -/
theorem rd_ruleB (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) :
    ∀ u, ∃ t ∈ presJ (rentry g (cr Z.Φ r)).2.1, Rd t ((Z.ruleB r h).j u) :=
  rd_presL Z.E (good_obL (Z.HR r h).bne (Z.HR r h).ble) (ol_obL M _ (Z.HR r h).bne) (Z.HR r h).pres

/-- The letter list of the strand of the left side of a rule is the listed strand. -/
theorem strand_lhs (r : Rule Z.Φ.n) :
    M.r.ol (Spaces.Graded.strS Z.ltr (r.lhs Z.Φ)).V = (strandOf VV g.lets (rLhs g.fac (cr Z.Φ r))).1 := by
  rw [Z.lhs_codes]; exact (rd_strand Z.E Z.Φ Z.HL _).1

/-- The letter list of the strand of the right side of a rule is the listed strand. -/
theorem strand_rhs (r : Rule Z.Φ.n) :
    M.r.ol (Spaces.Graded.strS Z.ltr r.rhs).V = (strandOf VV g.lets (rRhs (cr Z.Φ r))).1 := by
  rw [Z.rhs_codes]; exact (rd_strand Z.E Z.Φ Z.HL _).1

/-- The isometry `R` of a legal rule: the map with the listed matrix. -/
def ruleR' (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) :
    (Spaces.Graded.strS Z.ltr (r.lhs Z.Φ)).V ⟶ (Z.ruleB r h).X ⊗ (Spaces.Graded.strS Z.ltr r.rhs).V :=
  slotMap M _ _ (rentry g (cr Z.Φ r)).2.2.1

/-- The map of every legal rule is read by its listed form. -/
theorem rd_ruleR (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) : Rd (rForm g s (cr Z.Φ r)) (Z.ruleR' r h) :=
  rd_slotMap' Z.E (rd_strand Z.E Z.Φ Z.HL _).2.2.1 ((Z.ruleB_good r h).tensor (rd_strand Z.E Z.Φ Z.HL _).2.2.1)
    (Z.strand_lhs r) (by rw [M.r.ol_tensor, Z.ruleB_ol r h, Z.strand_rhs r]) (Z.HR r h).rdR

/-- The map of every legal rule times its adjoint is a positive multiple of the identity. -/
theorem exists_kappa (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) :
    ∃ c : ℝ, 0 < c ∧ Z.ruleR' r h ≫ M.d.adjoint (Z.ruleR' r h) = (c : ℂ) • 𝟙 _ :=
  iso_of_listed' M Z.E.hV (rd_strand Z.E Z.Φ Z.HL _).2.2.1 (Z.strand_lhs r) (Z.rd_ruleR r h)
    (Z.HR r h).isoR (Z.HR r h).invR

/-- **The rules of the string system from their entries** (Section 44). -/
def rules : GRules Z.ltr where
  B := Z.ruleB
  R := Z.ruleR'
  κ r h := Classical.choose (Z.exists_kappa r h)
  κ_pos r h := (Classical.choose_spec (Z.exists_kappa r h)).1
  R_iso r h := (Classical.choose_spec (Z.exists_kappa r h)).2

/-- The reduction of a legal rule has no member at an object of a single letter. -/
theorem nmem_at (r : Rule Z.Φ.n) (h : r.Legal Z.Φ) (P : Word (s.Sym ⊕ s.Rem)) {a : ℕ}
    (hP : M.r.ol (real (gl M.R M.D) P) = [a]) (ha : a ≤ s.dims.length) :
    (Z.rules.rd r h).NMem (ofWord (genWordCat M.d Dt.G) P) := by
  have E := Z.E
  have gP := good_greal (M := M) (g := g) E.hsym P
  have htZ : ∀ u, ∃ t ∈ [(ltabOf s g).tid [a]], Rd t ((ofWord (genWordCat M.d Dt.G) P).j u) := fun _ =>
    ⟨_, List.mem_singleton_self _, Reads.tid' E.hV gP hP⟩
  have hwl := rd_wrS Z.E Z.Φ Z.HL (ofWord _ P) gP htZ (r.lhs Z.Φ)
  have hwr := rd_wrS Z.E Z.Φ Z.HL (ofWord _ P) gP htZ r.rhs
  obtain ⟨h1, h2, g1, g2, -, hev⟩ := rd_strand Z.E Z.Φ Z.HL (r.lhs Z.Φ)
  obtain ⟨h1', h2', g1', g2', hc', -⟩ := rd_strand Z.E Z.Φ Z.HL r.rhs
  have hB := Z.rd_ruleB r h
  have gB := Z.ruleB_good r h
  have hN := rd_nT E (Z.rules.rd r h) _ _ _ _ h1 h2 hev h1' h2' hc' g1 g2 g1' g2' (Z.ruleB_ol r h) gB
    (Z.rd_ruleR r h) gP hP
  have hw := (Z.HR r h).nmem a ha
  rw [Z.lhs_codes, Z.rhs_codes] at hw
  have hm := mem_of_witnessed (X := (flatW Z.ltr (r.lhs Z.Φ) (ofWord _ P)).obj.tensor (Z.ruleB r h))
    (Y := (Z.ruleB r h).tensor (flatW Z.ltr r.rhs (ofWord _ P)).obj) E
    (fun p => by
      obtain ⟨t1, h1, r1⟩ := hwl p.1
      obtain ⟨t2, h2, r2⟩ := hB p.2
      exact ⟨_, mem_pairsT h1 h2, Reads.ttens E.hV r1 r2 (good_greal E.hsym _) (good_greal E.hsym _)⟩)
    (fun p => by
      obtain ⟨t1, h1, r1⟩ := hB p.1
      obtain ⟨t2, h2, r2⟩ := hwr p.2
      exact ⟨_, mem_pairsT h1 h2, Reads.ttens E.hV r1 r2 (good_greal E.hsym _) (good_greal E.hsym _)⟩)
    hN hw
  have s1 := PSim.tens (flatW_sim Z.ltr (r.lhs Z.Φ) (ofWord _ P)).symm (PSim.refl (Z.ruleB r h).pres)
  have s2 := PSim.tens (PSim.refl (Z.ruleB r h).pres) (flatW_sim Z.ltr r.rhs (ofWord _ P)).symm
  exact Mem.sim_tgt s2 (Mem.sim_src s1 hm)

/-- **The checks of the rules** from the witnessed memberships (Section 44). -/
theorem nchecks : Z.rules.NChecks := by
  intro r h
  refine ⟨Z.nmem_at r h .empty (ol_unit_zero Z.E.hV) (Nat.zero_le _), fun l => ?_⟩
  exact Z.nmem_at r h (.letter l) (M.ol_gl l) (gc_le Z.E.hsym l)

end BrAll

/-- **The grading letters of passing grading data are read by the letter entries** (exact readings). -/
theorem GradRd.LetRd.ofBrAll (Z : BrAll M Dt g) :
    GradRd.LetRd ⊥ M.r (s.mat A) s.rows s.cols VV (nO s g) s.gc g.lets g.wraps Z.ltr :=
  GradRd.LetRd.of_hl Z.E Z.Φ Z.HL

end SymPlGH.Decision.Compile.Bal.Graded
