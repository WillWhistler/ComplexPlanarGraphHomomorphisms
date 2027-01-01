module

public import SymPlGH.Decision.Bounded.Enum
public import SymPlGH.Decision.Branch.PrimProg

/-!
# The candidate certificates of Lemma 45.1

Theorem 45.2: the certificates of Lemma 45.1 at a code range over a list computed from
the code. `primCands c` lists every certificate whose numbers and list lengths are at most
`primBound c = 3 (N + rows + cols + 2)` with `N = Spec.tExp c` (`mem_primCands`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

/-- The bound of the candidate certificates. -/
def primBound (c : SheetCode) : ℕ := 3 * (Spec.tExp c + c.rows + c.cols + 2)

/-- **The candidate certificates of Lemma 45.1.** -/
def primCands (c : SheetCode) : List PrimCert := tyEnum Prog.certT (primBound c)

/-- The size bound `primBound` of the candidate certificates of Lemma 45.1 is computable. -/
theorem primBound_computable : Computable primBound := by
  have h1 : Computable fun c : SheetCode => Spec.tExp c := Spec.Prog.tExp_computable
  have hr : Primrec fun c : SheetCode => c.rows := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hc : Primrec fun c : SheetCode => c.cols := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hs := (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp h1 hr.to_comp) hc.to_comp) (Computable.const 2))
  exact (Primrec.nat_mul.to_comp.comp (Computable.const 3) hs).of_eq fun _ => rfl

/-- The list of candidate certificates of Lemma 45.1 at a code is computable. -/
theorem primCands_computable : Computable primCands :=
  ((tyEnum_computable Prog.certT).comp primBound_computable).of_eq fun _ => rfl

/-! ### Membership in the enumeration -/

/-- Every `k ≤ n` occurs in the enumeration of naturals up to `n`. -/
theorem mem_tyEnum_nat {k n : ℕ} (h : k ≤ n) : k ∈ tyEnum .nat n := by
  simp [tyEnum]; omega

/-- The pair of enumerated values is enumerated. -/
theorem mem_tyEnum_prod {a b : Ty} {n : ℕ} {x : a.denote} {y : b.denote}
    (hx : x ∈ tyEnum a n) (hy : y ∈ tyEnum b n) : ((x, y) : (Ty.prod a b).denote) ∈ tyEnum (.prod a b) n :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, hy, rfl⟩⟩

/-- A list of at most `n` enumerated values is enumerated. -/
theorem mem_tyEnum_list {a : Ty} {n : ℕ} {l : List a.denote} (hl : l.length ≤ n)
    (h : ∀ y ∈ l, y ∈ tyEnum a n) : (l : (Ty.list a).denote) ∈ tyEnum (.list a) n :=
  mem_listsLe _ n l hl h

/-- An optional value with enumerated content is enumerated. -/
theorem mem_tyEnum_option {a : Ty} {n : ℕ} {o : Option a.denote}
    (h : ∀ y, o = some y → y ∈ tyEnum a n) : (o : (Ty.option a).denote) ∈ tyEnum (.option a) n := by
  cases o with
  | none => exact List.mem_cons_self
  | some y => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, h y rfl, rfl⟩)

/-- A list of at most `n` naturals each at most `n` is enumerated. -/
theorem mem_tyEnum_natList {n : ℕ} {l : List ℕ} (hl : l.length ≤ n) (h : ∀ y ∈ l, y ≤ n) :
    (l : (Ty.list .nat).denote) ∈ tyEnum (.list .nat) n :=
  mem_tyEnum_list hl fun y hy => mem_tyEnum_nat (h y hy)

/-- **A certificate whose numbers and list lengths are at most the bound is a candidate.** -/
theorem mem_primCands {c : SheetCode} {w : PrimCert}
    (hq : w.q ≤ primBound c)
    (hlc : w.leftClass.length ≤ primBound c ∧ ∀ y ∈ w.leftClass, y ≤ primBound c)
    (hrc : w.rightClass.length ≤ primBound c ∧ ∀ y ∈ w.rightClass, y ≤ primBound c)
    (hlr : w.leftRep.length ≤ primBound c ∧ ∀ y ∈ w.leftRep, y ≤ primBound c)
    (hrr : w.rightRep.length ≤ primBound c ∧ ∀ y ∈ w.rightRep, y ≤ primBound c)
    (hm : w.m ≤ primBound c) (hn : w.n ≤ primBound c)
    (hrs : w.rowSplit.length ≤ primBound c ∧ ∀ y ∈ w.rowSplit, y.1 ≤ primBound c ∧ y.2 ≤ primBound c)
    (hcs : w.colSplit.length ≤ primBound c ∧ ∀ y ∈ w.colSplit, y.1 ≤ primBound c ∧ y.2 ≤ primBound c)
    (ho : w.oddPeriod ≤ primBound c) (ht : w.t ≤ primBound c) (hp : w.period ≤ primBound c)
    (hce : w.couponExponent ≤ primBound c)
    (hcx : w.cExp.length ≤ primBound c ∧ ∀ u ∈ w.cExp, u.length ≤ primBound c ∧ ∀ y ∈ u, y ≤ primBound c)
    (hmo : w.moments.length ≤ primBound c ∧ ∀ u ∈ w.moments, u.length ≤ primBound c ∧
      ∀ o ∈ u, ∀ f, o = some f → f.length ≤ primBound c ∧ ∀ o' ∈ f, ∀ e, o' = some e → e ≤ primBound c)
    (hbl : w.bLoc.length ≤ primBound c ∧ ∀ u ∈ w.bLoc, u.length ≤ primBound c ∧
      ∀ o ∈ u, ∀ i, o = some i → i ≤ primBound c) :
    w ∈ primCands c := by
  obtain ⟨⟨q, lc, rc, lr, rr⟩, ⟨m, n, rs, cs⟩, ⟨op, t, per, ce, cx, mo, bl⟩⟩ := w
  have hpair : ∀ (s : List (ℕ × ℕ)), s.length ≤ primBound c →
      (∀ y ∈ s, y.1 ≤ primBound c ∧ y.2 ≤ primBound c) →
      (s : (Ty.list (.prod .nat .nat)).denote) ∈ tyEnum (.list (.prod .nat .nat)) (primBound c) :=
    fun s hl h => mem_tyEnum_list hl fun y hy =>
      mem_tyEnum_prod (mem_tyEnum_nat (h y hy).1) (mem_tyEnum_nat (h y hy).2)
  refine mem_tyEnum_prod (mem_tyEnum_prod (mem_tyEnum_nat hq) (mem_tyEnum_prod
    (mem_tyEnum_natList hlc.1 hlc.2) (mem_tyEnum_prod (mem_tyEnum_natList hrc.1 hrc.2)
      (mem_tyEnum_prod (mem_tyEnum_natList hlr.1 hlr.2) (mem_tyEnum_natList hrr.1 hrr.2)))))
    (mem_tyEnum_prod (mem_tyEnum_prod (mem_tyEnum_nat hm) (mem_tyEnum_prod (mem_tyEnum_nat hn)
      (mem_tyEnum_prod (hpair _ hrs.1 hrs.2) (hpair _ hcs.1 hcs.2))))
      (mem_tyEnum_prod (mem_tyEnum_nat ho) (mem_tyEnum_prod (mem_tyEnum_nat ht)
        (mem_tyEnum_prod (mem_tyEnum_nat hp) (mem_tyEnum_prod (mem_tyEnum_nat hce)
          (mem_tyEnum_prod ?_ (mem_tyEnum_prod ?_ ?_)))))))
  · exact mem_tyEnum_list hcx.1 fun u hu => mem_tyEnum_natList (hcx.2 u hu).1 (hcx.2 u hu).2
  · refine mem_tyEnum_list hmo.1 fun u hu => mem_tyEnum_list (hmo.2 u hu).1 fun o ho => ?_
    refine mem_tyEnum_option fun f hf => ?_
    obtain ⟨hfl, hfe⟩ := (hmo.2 u hu).2 o ho f hf
    exact mem_tyEnum_list hfl fun o' ho' => mem_tyEnum_option fun e he => mem_tyEnum_nat (hfe o' ho' e he)
  · exact mem_tyEnum_list hbl.1 fun u hu => mem_tyEnum_list (hbl.2 u hu).1 fun o ho =>
      mem_tyEnum_option fun i hi => mem_tyEnum_nat ((hbl.2 u hu).2 o ho i hi)

end SymPlGH.Decision.Branch
