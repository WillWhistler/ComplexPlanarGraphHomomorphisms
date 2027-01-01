module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalReadCaps

/-!
# The reader slots of an expression

See Section 14. An expression forced up to its reader layers (`ForcedR`: natural
coupons, readers only in reader layers directly after or before a forced expression) has its consistent labelling
fixed by the slots of its readers: the forced parts have one consistent labelling, a reader layer is read from its
slots, and the top labels are products. The coordinates of these slots in the labels (`readSlots`, in the order of
`Expr.encode`) are therefore the free labels of a word node of a compressed expansion: those of the read cups and
read caps, of the read letter cups of a strip, of the read units and duplications of COPY.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (Forced ForcedR OExpr readsOn readsSlots castSource castTarget)

section Slots

variable {n : ℕ} {S : CouponSignature n}

/-- **The coordinates of the slots of the readers of an expression**, in the order of `Expr.encode`. -/
def readSlots : ∀ {u v : List (Fin n)}, Expr S u v → List ℕ
  | _, _, .coupon _ => []
  | _, _, .id _ => []
  | _, _, .read _ => [1]
  | _, _, .comp f g => (readSlots f).map (· + 1) ++ (readSlots g).map (· + (1 + Expr.arity f))
  | _, _, .tensor f g => (readSlots f).map (· + 1) ++ (readSlots g).map (· + (1 + Expr.arity f))

/-- Casting the source word of an expression does not change its reader slots. -/
theorem readSlots_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    readSlots (castSource h e) = readSlots e := by
  subst h; rfl

/-- Casting the target word of an expression does not change its reader slots. -/
theorem readSlots_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    readSlots (castTarget h e) = readSlots e := by
  subst h; rfl

/-- Every reader slot of an expression is below its arity. -/
theorem readSlots_lt : ∀ {u v : List (Fin n)} (e : Expr S u v), ∀ p ∈ readSlots e, p < Expr.arity e
  | _, _, .coupon _ => fun _ h => absurd h List.not_mem_nil
  | _, _, .id _ => fun _ h => absurd h List.not_mem_nil
  | _, _, .read _ => fun p h => by
      rw [List.mem_singleton.mp h]; simp [Expr.arity]
  | _, _, .comp f g => fun p h => by
      simp only [readSlots, List.mem_append, List.mem_map] at h
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have := readSlots_lt f x hx; simp only [Expr.arity]; omega
      · have := readSlots_lt g x hx; simp only [Expr.arity]; omega
  | _, _, .tensor f g => fun p h => by
      simp only [readSlots, List.mem_append, List.mem_map] at h
      rcases h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have := readSlots_lt f x hx; simp only [Expr.arity]; omega
      · have := readSlots_lt g x hx; simp only [Expr.arity]; omega

/-- A forced expression has no reader slots. -/
theorem readSlots_forced {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} :
    ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Forced R laws e → readSlots e = []
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by simp [readSlots, readSlots_forced f h.1, readSlots_forced g h.2]
  | _, _, .tensor f g, h => by simp [readSlots, readSlots_forced f h.1, readSlots_forced g h.2]

/-- The reader slots of the reads of a word are the reads slots of the word. -/
theorem readSlots_readsOn : ∀ ls : List (Fin n), readSlots (readsOn (S := S) ls) = readsSlots ls
  | [] => rfl
  | a :: ls => by
      change readSlots (castSource _ (Expr.tensor (Expr.read (S := S) a) (readsOn ls))) = _
      rw [readSlots_castSource]
      simp only [readSlots, readSlots_readsOn ls]
      simp [SymPlGH.Record.Direct.readsSlots, Expr.arity]

end Slots

section Labels

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The labels of a read layer are fixed by its slots**: the identities beside the readers carry the label `1`. -/
theorem labels_eq_of_readLayer : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Expr.IsReadLayer e →
    ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (t : List (Fin d)), R.ConsistentNode laws e ℓ →
      R.ConsistentNode laws e ℓ' → Agrees code hr e ℓ (readSlots e) t → Agrees code hr e ℓ' (readSlots e) t → ℓ = ℓ'
  | _, _, .coupon _, h, _, _, _, _, _, _, _ => h.elim
  | _, _, .id _, _, ℓ, ℓ', _, hc, hc', _, _ => (show ℓ = 1 from hc).trans (show ℓ' = 1 from hc').symm
  | _, _, .read _, _, ℓ, ℓ', t, hc, hc', hy, hy' => by
      unfold Agrees at hy hy'
      rcases hy with _ | ⟨hp, hrest⟩
      rcases hy' with _ | ⟨hp', _⟩
      simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hp hp'
      have h2 : ℓ.2 = ℓ'.2 := by
        apply Fin.ext
        have := congrArg Fin.val (hp.trans hp'.symm)
        simpa [Expr.readerLetter] using this
      exact Prod.ext ((show ℓ.1 = 1 from hc).trans (show ℓ'.1 = 1 from hc').symm) h2
  | _, _, .comp _ _, h, _, _, _, _, _, _, _ => h.elim
  | _, _, .tensor f g, h, ℓ, ℓ', t, hc, hc', hy, hy' => by
      obtain ⟨hyf, hyg⟩ := agrees_arms code hr (readSlots_lt f) hy
      obtain ⟨hyf', hyg'⟩ := agrees_arms code hr (readSlots_lt f) hy'
      have ef := labels_eq_of_readLayer f h.1 ℓ.2.1 ℓ'.2.1 _ hc.1 hc'.1 hyf hyf'
      have eg := labels_eq_of_readLayer g h.2 ℓ.2.2 ℓ'.2.2 _ hc.2.1 hc'.2.1 hyg hyg'
      have e1 : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, ef, eg]
      exact Prod.ext e1 (Prod.ext ef eg)

/-- **The consistent labels of an expression forced up to its reader layers are fixed by its reader slots**
(Lemma 14.34). -/
theorem labels_eq_of_readSlots : ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), ForcedR R laws e →
    ∀ (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (t : List (Fin d)), R.ConsistentNode laws e ℓ →
      R.ConsistentNode laws e ℓ' → Agrees code hr e ℓ (readSlots e) t → Agrees code hr e ℓ' (readSlots e) t → ℓ = ℓ'
  | _, _, .coupon _, hF, ℓ, ℓ', _, hc, hc', _, _ => (hc hF).trans (hc' hF).symm
  | _, _, .id _, _, ℓ, ℓ', _, hc, hc', _, _ => (show ℓ = 1 from hc).trans (show ℓ' = 1 from hc').symm
  | _, _, .read _, hF, _, _, _, _, _, _, _ => hF.elim
  | _, _, .comp f g, hF, ℓ, ℓ', t, hc, hc', hy, hy' => by
      obtain ⟨hyf, hyg⟩ := agrees_arms code hr (readSlots_lt f) hy
      obtain ⟨hyf', hyg'⟩ := agrees_arms code hr (readSlots_lt f) hy'
      have key : ℓ.2.1 = ℓ'.2.1 ∧ ℓ.2.2 = ℓ'.2.2 := by
        rcases hF with ⟨hf, hg⟩ | ⟨hf, hg⟩ | ⟨hf, hg⟩
        · exact ⟨labels_eq_of_readSlots f hf _ _ _ hc.1 hc'.1 hyf hyf',
            labels_eq_of_readSlots g hg _ _ _ hc.2.1 hc'.2.1 hyg hyg'⟩
        · exact ⟨SymPlGH.Record.Direct.forced_unique f hf _ _ hc.1 hc'.1,
            labels_eq_of_readLayer code hr g hg _ _ _ hc.2.1 hc'.2.1 hyg hyg'⟩
        · exact ⟨labels_eq_of_readLayer code hr f hf _ _ _ hc.1 hc'.1 hyf hyf',
            SymPlGH.Record.Direct.forced_unique g hg _ _ hc.2.1 hc'.2.1⟩
      have e1 : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, key.1, key.2]
      exact Prod.ext e1 (Prod.ext key.1 key.2)
  | _, _, .tensor f g, hF, ℓ, ℓ', t, hc, hc', hy, hy' => by
      obtain ⟨hyf, hyg⟩ := agrees_arms code hr (readSlots_lt f) hy
      obtain ⟨hyf', hyg'⟩ := agrees_arms code hr (readSlots_lt f) hy'
      have ef := labels_eq_of_readSlots f hF.1 _ _ _ hc.1 hc'.1 hyf hyf'
      have eg := labels_eq_of_readSlots g hF.2 _ _ _ hc.2.1 hc'.2.1 hyg hyg'
      have e1 : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, ef, eg]
      exact Prod.ext e1 (Prod.ext ef eg)

/-- The reader slots of a read cup are its turn coordinates. -/
theorem readSlots_readCup (lo : SymPlGH.Record.Direct.Letter → Fin R.letters)
    (letterCup : ∀ a : SymPlGH.Record.Direct.Letter, OExpr R.signature [] [lo a, lo (SymPlGH.Record.Direct.dualLetter a)])
    (hF : ∀ a, Forced R laws (letterCup a)) (w : SymPlGH.Record.Direct.Word) :
    readSlots (SymPlGH.Record.Direct.readCup lo letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map lo)).map
        (· + (1 + Expr.arity (SymPlGH.Record.Direct.wordCup lo letterCup w))) := by
  change (readSlots (SymPlGH.Record.Direct.wordCup lo letterCup w)).map (· + 1) ++ _ = _
  rw [readSlots_forced _ (forced_wordCup_of (laws := laws) lo letterCup hF w), readSlots_readsOn]
  rfl

/-- The reader slots of a read cap are its turn coordinates. -/
theorem readSlots_readCap (lo : SymPlGH.Record.Direct.Letter → Fin R.letters)
    (letterCap : ∀ a : SymPlGH.Record.Direct.Letter, OExpr R.signature [lo (SymPlGH.Record.Direct.dualLetter a), lo a] [])
    (hF : ∀ a, Forced R laws (letterCap a)) (w : SymPlGH.Record.Direct.Word) :
    readSlots (SymPlGH.Record.Direct.readCap lo letterCap w) =
      (readsSlots ((WordNode.dualWord w ++ w).map lo)).map (· + 1) := by
  change (readSlots (readsOn (S := R.signature) ((WordNode.dualWord w ++ w).map lo))).map (· + 1) ++
    (readSlots (SymPlGH.Record.Direct.wordCap lo letterCap w)).map _ = _
  rw [readSlots_forced _ (forced_wordCap_of (laws := laws) lo letterCap hF w), readSlots_readsOn]
  simp

end Labels

end SymPlGH.Evaluation.Odd.Record
