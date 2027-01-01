module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartSign

/-!
# Oppositely oriented coupon ports on a closed run

Count signed weight on a complete run, including crossings and arbitrary selections.
A missing negative coupon port forces every coupon contribution to have one sign.
The closed boundary then forces that run to contain no coupon port at all.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {r : Record} {D : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐒" => P.R.signature


private theorem opp_weight (hinj : Cat.LettersApart) : WeightOK Cat (fun a => -orientW Cat a) := by
  have hw := weightOK_orient hinj
  exact ⟨fun a ha => congrArg Neg.neg (hw.dual a ha),
    fun a ha b hb he hc => congrArg Neg.neg (hw.same a ha b hb he hc)⟩

private theorem opp_join {W : WordProgram} {x u v : ℕ × ℕ} {φ : Bool}
    (h : RunJoins W D 0 u v φ) : RunLinked W D x u ↔ RunLinked W D x v := by
  have huv : RunLinked W D u v := .rel _ _ ⟨φ, h⟩
  exact ⟨fun hu => .trans _ _ _ hu huv, fun hv => .trans _ _ _ hv (.symm _ _ huv)⟩

private theorem opp_bands (x : ℕ × ℕ) :
    BandsConst (Cat := Cat) (wsr := r.program) D (RunLinked 𝐖 D x) := by
  intro p hp k u v hu hv
  obtain ⟨φ, hφ⟩ := runJoins_of_compPairs 𝐖 D 0 hp hu hv
  exact opp_join hφ

private inductive OccBlocks : CExpr 𝐒 → Prop
  | occ (k : Fin P.R.signature.coupons) : OccBlocks (.occ k)
  | read (a : Fin P.R.letters) : OccBlocks (.read a)
  | sel (ls : List (Fin P.R.letters)) : OccBlocks (.select ls)

private theorem opp_blocks : ∀ e : CExpr 𝐒, BlocksOf (P := P) (OccBlocks (P := P)) e
  | .occ k => .block (.occ k)
  | .read a => .block (.read a)
  | .select ls => .block (.sel ls)
  | .identity p => .identity p
  | .cup p => .cup p
  | .cap p => .cap p
  | .table l s t => .table l s t
  | .comp f g => .comp (opp_blocks f) (opp_blocks g)
  | .tensor f g => .tensor (opp_blocks f) (opp_blocks g)

private def NoPortAt (C : ℕ × ℕ → Prop) (e : CExpr 𝐒) (o : ℕ) : Prop :=
  ∀ (p : ℕ) (k : Fin P.R.signature.coupons), (p, CExpr.occ k) ∈ leavesFrom e o →
    (∀ j < (P.R.signature.input k).length, ¬ C (p,j)) ∧
    (∀ j < (P.R.signature.output k).length, ¬ C (p,(P.R.signature.input k).length+j))

private theorem opp_clear {C : ℕ × ℕ → Prop} {e : CExpr 𝐒} {o : ℕ}
    (hb : BlocksGoodAt (P := P) OccBlocks (NoPortAt C) e o) : NoPortAt C e o := by
  induction hb with
  | identity | cup | cap | table => simp [NoPortAt, leavesFrom]
  | block _ h => exact h
  | comp _ _ ih ig | tensor _ _ ih ig =>
    intro p k hm
    simp only [leavesFrom, List.mem_append] at hm
    exact hm.elim (ih p k) (ig p k)

private theorem opp_select {x : ℕ × ℕ} {wt : Fin P.R.letters → ℤ} {o : ℕ} {ls U V : List (Fin P.R.letters)}
    (hs : SitsAt Cat r.program D (.select ls) o)
    (ht : CExpr.Typed P.X 𝐖 (.select ls) U V) :
    imb (RunLinked 𝐖 D x) wt 𝐖 (.select (S := 𝐒) ls) o U V = 0 := by
  obtain ⟨hU, hV⟩ := typed_select_inv ht
  subst U V
  rw [imb, sub_eq_zero]
  apply slotSum_congr _ (by simp [runTgt, runSrc, lettersAt])
  intro k hk hk'
  have hk0 : k < ls.length := by simpa [runTgt] using hk
  have hj : RunJoins 𝐖 D 0 (o, ls.length + k) (o, k) false :=
    hs.2.2 _ _ _ ⟨k, hk0, rfl, rfl, rfl⟩
  simpa only [runTgt, runSrc, lettersAt, List.getElem_map, List.getElem_range] using
    (opp_join (x := x) hj)

private theorem opp_src {W : WordProgram} {o j : ℕ} {k : Fin P.R.signature.coupons}
    (hj : j < (P.R.signature.input k).length) :
    (runSrc W (.occ (S := 𝐒) k) o)[j]? = some ((o,j), false) := by
  refine List.getElem?_eq_some_iff.mpr ⟨by simpa [runSrc, lettersAt] using hj, ?_⟩
  simp [runSrc, lettersAt]

private theorem opp_tgt {W : WordProgram} {o j : ℕ} {k : Fin P.R.signature.coupons}
    (hj : j < (P.R.signature.output k).length) :
    (runTgt W (.occ (S := 𝐒) k) o)[j]? = some ((o,(P.R.signature.input k).length+j), false) := by
  refine List.getElem?_eq_some_iff.mpr ⟨by simpa [runTgt] using hj, ?_⟩
  simp [runTgt]

local notation "𝐶" => RunLinked (Cat.plusProgram r.program) D x
local notation "𝐴" => (fun a => -orientW Cat a)

private theorem opp_occ {x : ℕ × ℕ} {o : ℕ} {k : Fin P.R.signature.coupons}
    (hn : ∀ z, 𝐶 z → ¬ DiscOccPort Cat D z (-1))
    (hm : (o, CExpr.occ k) ∈ leavesFrom D 0) :
    imb (𝐶) 𝐴 𝐖 (.occ (S := 𝐒) k) o (P.R.signature.input k) (P.R.signature.output k) ≤ 0 ∧
    (imb (𝐶) 𝐴 𝐖 (.occ (S := 𝐒) k) o (P.R.signature.input k) (P.R.signature.output k) = 0 →
      NoPortAt (P := P) (𝐶) (.occ k) o) := by
  have hs := slotSum_nonneg (𝐶) 𝐴 (runSrc 𝐖 (.occ (S := 𝐒) k) o) (P.R.signature.input k) (by
    intro j u a hu ha hC
    rw [opp_src (List.getElem?_eq_some_iff.mp ha).1, Option.some.injEq] at hu
    subst u
    have ho : orientW Cat a ≠ -(-1) := fun he =>
      hn (o,j) hC ⟨k,hm,.inl ⟨a,ha,he⟩⟩
    have : orientW Cat a = -1 ∨ orientW Cat a = 1 := by unfold orientW; split <;> simp
    omega)
  have ht := slotSum_nonpos (𝐶) 𝐴 (runTgt 𝐖 (.occ (S := 𝐒) k) o) (P.R.signature.output k) (by
    intro j u a hu ha hC
    rw [opp_tgt (List.getElem?_eq_some_iff.mp ha).1, Option.some.injEq] at hu
    subst u
    have ho : orientW Cat a ≠ -1 := fun he =>
      hn (o,(P.R.signature.input k).length+j) hC ⟨k,hm,.inr ⟨j,a,rfl,ha,he⟩⟩
    have : orientW Cat a = -1 ∨ orientW Cat a = 1 := by unfold orientW; split <;> simp
    omega)
  unfold imb
  refine ⟨by omega, ?_⟩
  intro h0 p k' hk
  simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.occ.injEq] at hk
  obtain ⟨rfl,rfl⟩ := hk
  exact ⟨fun i hi => hs.2 (by omega) i _ (opp_src hi) hi,
    fun j hj => ht.2 (by omega) j _ (opp_tgt hj) hj⟩

private theorem opp_leaf {x : ℕ × ℕ} (hn : ∀ z, 𝐶 z → ¬ DiscOccPort Cat D z (-1))
    (e : CExpr 𝐒) (o : ℕ) (U V : List (Fin P.R.letters))
    (hb : OccBlocks (P := P) e) (hs : SitsAt Cat r.program D e o) (ht : CExpr.Typed P.X 𝐖 e U V) :
    imb (𝐶) 𝐴 𝐖 e o U V ≤ 0 ∧ (imb (𝐶) 𝐴 𝐖 e o U V = 0 → NoPortAt (P := P) (𝐶) e o) := by
  cases hb with
  | occ k =>
    obtain ⟨rfl, rfl⟩ := typed_occ_inv' ht
    exact opp_occ hn (hs.2.1 (o, .occ k) (by simp [leavesFrom]))
  | read a =>
    have hj : RunJoins 𝐖 D 0 (o,1) (o,0) false := hs.2.2 _ _ _ ⟨rfl,rfl,rfl⟩
    rw [imb_read a o U V ht (opp_join hj)]
    exact ⟨le_refl _, fun _ => by simp [NoPortAt, leavesFrom]⟩
  | sel ls =>
    rw [opp_select hs ht]
    exact ⟨le_refl _, fun _ => by simp [NoPortAt, leavesFrom]⟩

/-- On a closed disc text, the full run from a positive coupon port contains a negative
coupon port. Selections of any width preserve the run balance pointwise. -/
theorem disc_opp_port
    (hinj : Cat.LettersApart) (hl : Cat.WordsListed r.program) (hc : ColTables Cat r.program D)
    (ht : CExpr.Typed P.X (Cat.plusProgram r.program) D [] []) {x : ℕ × ℕ} (hx : DiscOccPort Cat D x 1) :
    ∃ z, RunLinked (Cat.plusProgram r.program) D x z ∧ DiscOccPort Cat D z (-1) := by
  by_contra hnone
  have hn : ∀ z, 𝐶 z → ¬ DiscOccPort Cat D z (-1) := fun z hz hm => hnone ⟨z,hz,hm⟩
  have h := blocks_balance (opp_weight hinj) hl (NoPortAt (P := P) (𝐶))
    (opp_bands (Cat := Cat) (r := r) x) hc
    (fun _ _ _ _ hm _ _ _ hj => opp_join (runJoins_of_leafAt D 0 hm hj))
    (opp_leaf hn) (opp_blocks D) 0 (subAt_self D) ht
  have h0 := opp_clear (h.2 (by simp [imb]))
  obtain ⟨k,hk,hh⟩ := hx
  obtain ⟨hsrc,htgt⟩ := h0 x.1 k hk
  have hself : 𝐶 x := .refl _
  rcases hh with ⟨a,ha,-⟩ | ⟨j,a,hj,ha,-⟩
  · exact hsrc x.2 (List.getElem?_eq_some_iff.mp ha).1 hself
  · apply htgt j (List.getElem?_eq_some_iff.mp ha).1
    rw [← hj]
    exact hself


end SymPlGH.Paper.Section14Composite
