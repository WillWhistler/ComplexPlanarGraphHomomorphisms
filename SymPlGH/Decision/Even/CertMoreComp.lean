module

public import SymPlGH.Decision.Even.CertMore
public import SymPlGH.Decision.Even.CertContain

/-!
# The identities of Theorem 42.1 are computable

See Theorem 45.2. The identities `moreOf` of an
even certificate are built from the integer data of its shape, its layout and its roles by list operations,
so they are primitive recursive in the shape and the layout (`moreOf_primrec`), and computable as the
parameter `more` of `evenValid` requires (`moreOf_computable`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run Primrec

/-! ### Word blocks as a table -/

/-- The row `[h^W_{ji} | i < q]` of the word blocks, built letter by letter. -/
def wbTab (q : ℕ) (u : ℕ → ℕ) (ls : List (ℕ × ℕ)) (j : ℕ) : List (List MTok) :=
  ls.foldr (fun dp T => (List.range q).map fun i => sumToks ((List.range q).map fun k =>
      bin (blockToks dp.1 dp.2 (u k) (u i)) (T.getD k []) 3))
    ((List.range q).map fun i => if j = i then [(1, 1, 0)] else zeroToks 1)

/-- Row `i < q` of the table `wbTab` is `wbT q u ls j i`. -/
theorem wbTab_getD (q : ℕ) (u : ℕ → ℕ) (j : ℕ) :
    ∀ ls : List (ℕ × ℕ), ∀ i < q, (wbTab q u ls j).getD i [] = wbT q u ls j i
  | [], i, hi => by
    simp only [wbTab, List.foldr_nil, wbT]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  | (d, p) :: ls, i, hi => by
    simp only [wbTab, List.foldr_cons, wbT]
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    congr 1
    apply List.map_congr_left
    intro k hk
    have := wbTab_getD q u j ls k (List.mem_range.1 hk)
    simp only [wbTab] at this
    rw [this]

/-- The naturality identities of a slot are the entry identities at each pair of positions. -/
theorem natIds_eq (q : ℕ) (u : ℕ → ℕ) (ls : List (ℕ × ℕ)) (t : ℕ) :
    natIds (q := q) (u := u) ls t = (List.range q).flatMap fun j => (List.range q).map fun i =>
      if j = i then (bin ((wbTab q u ls i).getD i []) (slotTok t) 2, slotTok t)
      else zeroId (bin ((wbTab q u ls j).getD i []) (slotTok t) 2) := by
  unfold natIds
  refine List.flatMap_congr fun j hj => List.map_congr_left fun i hi => ?_
  rw [wbTab_getD q u i ls i (List.mem_range.1 hi), wbTab_getD q u j ls i (List.mem_range.1 hi)]

/-- The own-orientation decoder identities are the entry identities at each pair of positions. -/
theorem ownIds_eq (q : ℕ) (u : ℕ → ℕ) (ls : List (ℕ × ℕ)) (D : ℕ) :
    ownIds (q := q) (u := u) ls D = (List.range q).flatMap fun j => (List.range q).map fun i =>
      if j = i then (bin (rowToks (u j) D) ((wbTab q u ls j).getD j []) 2, rowToks (u j) D)
      else zeroId (bin (rowToks (u j) D) ((wbTab q u ls j).getD i []) 2) := by
  unfold ownIds
  refine List.flatMap_congr fun j hj => List.map_congr_left fun i hi => ?_
  rw [wbTab_getD q u j ls j (List.mem_range.1 hj), wbTab_getD q u j ls i (List.mem_range.1 hi)]

/-- The opposite-orientation decoder identity at `(a, b)` equates the summed crossing with the
    decoder entry. -/
theorem oppId_eq (q : ℕ) (u : ℕ → ℕ) (κ : ℕ → List MTok) (D : ℕ) (ls : List (ℕ × ℕ)) {c' a b : ℕ} (hb : b < q) :
    oppId q u κ D ls c' a b = (sumToks ((List.range q).map fun y => bin (κ y) (rowToks (u y) D) 3),
      bin (rowToks (u c') D) ((wbTab q u ls a).getD b []) 2) := by
  unfold oppId
  rw [wbTab_getD q u a ls b hb]

/-- `find?` is a right fold that keeps the first match. -/
theorem find?_eq_foldr {β : Type} (p : β → Bool) (l : List β) :
    l.find? p = l.foldr (fun e acc => if p e then some e else acc) none := by
  induction l with
  | nil => rfl
  | cons e l ih => cases h : p e <;> simp [h, ih]

/-- The second header of a shape is read from its second extra identity. -/
theorem header2_eq (s : Shape) : header2 s = ((s.extra.getD 1 ([], [])).1.headI).2.2 := by
  unfold header2
  rcases s.extra.getD 1 ([], []) with ⟨_ | ⟨t, l⟩, r⟩ <;> rfl

/-- The slot of a letter on a shore is read from the role table. -/
theorem slot_eq (R : EvenRoles) (sh : Bool) (a : SymPlGH.Record.Direct.Letter) :
    R.slot sh a = cond sh (cond a.2 (R.letter a.1).2.2.2.2.1 (R.letter a.1).2.2.2.1)
      (cond a.2 (R.letter a.1).2.2.1 (R.letter a.1).2.1) := by
  obtain ⟨x, b⟩ := a
  cases sh <;> cases b <;> rfl

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {d p k f g h : α → ℕ}

/-- `leftToks` is primitive recursive in its arguments. -/
theorem pr_leftToks (hd : Primrec d) (hk : Primrec k) : Primrec fun a => leftToks (d a) (k a) :=
  pr_bin (pr_cons (pr_tok (const 1) hd (const 0)) pr_nil)
    (list_append.comp (pr_slotTok hk) (const [((4, 0, 0) : MTok)])) (const 3)

/-- `rightToks` is primitive recursive in its arguments. -/
theorem pr_rightToks (hd : Primrec d) (hk : Primrec k) : Primrec fun a => rightToks (d a) (k a) :=
  pr_bin (pr_slotTok hk) (pr_cons (pr_tok (const 1) hd (const 0)) pr_nil) (const 3)

/-- `blockToks` is primitive recursive in its arguments. -/
theorem pr_blockToks (hd : Primrec d) (hp : Primrec p) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => blockToks (d a) (p a) (f a) (g a) :=
  pr_bin (pr_bin (pr_leftToks hd hf) (pr_slotTok hp) (const 2)) (pr_rightToks hd hg) (const 2)

/-- `uq` is primitive recursive in its arguments. -/
theorem pr_uq (hS : Primrec S) (hL : Primrec L) (hk : Primrec k) : Primrec fun a => uq (S a) (L a) (k a) :=
  pr_unitP hS hL hk

/-- `uqq` is primitive recursive in its arguments. -/
theorem pr_uqq (hS : Primrec S) (hL : Primrec L) (hk : Primrec k) : Primrec fun a => uqq (S a) (L a) (k a) :=
  pr_unitPP hS hL hk

/-- `bT` is primitive recursive in its arguments. -/
theorem pr_bT (hS : Primrec S) (hL : Primrec L) (hd : Primrec d) (hp : Primrec p) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => bT (d a) (p a) (uq (S a) (L a)) (f a) (g a) :=
  pr_blockToks hd hp (pr_uq hS hL hf) (pr_uq hS hL hg)

/-- `zeroId` is primitive recursive in its arguments. -/
theorem pr_zeroId {X : α → List MTok} (hX : Primrec X) : Primrec fun a => zeroId (X a) :=
  Primrec.pair (pr_bin hX hX (const 5)) hX

/-- `magicIds` is primitive recursive in its arguments. -/
theorem pr_magicIds (hS : Primrec S) (hL : Primrec L) (hd : Primrec d) (hp : Primrec p) :
    Primrec fun a => magicIds (d a) (p a) (L a).P (uq (S a) (L a)) := by
  have hq : Primrec fun a => List.range (L a).P := list_range.comp (pr_P hL)
  -- contexts
  have a1 : Primrec fun z : α × ℕ => z.1 := fst
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have a3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
  have B2 : ∀ {f g : (α × ℕ) × ℕ → ℕ}, Primrec f → Primrec g →
      Primrec fun z => bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) (f z) (g z) :=
    fun hf hg => pr_bT (hS.comp a2) (hL.comp a2) (hd.comp a2) (hp.comp a2) hf hg
  have B3 : ∀ {f g : ((α × ℕ) × ℕ) × ℕ → ℕ}, Primrec f → Primrec g →
      Primrec fun z => bT (d z.1.1.1) (p z.1.1.1) (uq (S z.1.1.1) (L z.1.1.1)) (f z) (g z) :=
    fun hf hg => pr_bT (hS.comp a3) (hL.comp a3) (hd.comp a3) (hp.comp a3) hf hg
  have hj2 : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hi2 : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have hj3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have hi3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hk3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.2 := snd
  have kpart : Primrec fun z : ((α × ℕ) × ℕ) × ℕ =>
      (if z.1.1.2 = z.2 then [] else [zeroId (bin (bT (d z.1.1.1) (p z.1.1.1) (uq (S z.1.1.1) (L z.1.1.1)) z.1.1.2 z.1.2)
        (bT (d z.1.1.1) (p z.1.1.1) (uq (S z.1.1.1) (L z.1.1.1)) z.2 z.1.2) 2)]) ++
      (if z.1.2 = z.2 then [] else [zeroId (bin (bT (d z.1.1.1) (p z.1.1.1) (uq (S z.1.1.1) (L z.1.1.1)) z.1.1.2 z.1.2)
        (bT (d z.1.1.1) (p z.1.1.1) (uq (S z.1.1.1) (L z.1.1.1)) z.1.1.2 z.2) 2)]) :=
    list_append.comp
      (Primrec.ite (Primrec.eq.comp hj3 hk3) (const [])
        (pr_cons (pr_zeroId (pr_bin (B3 hj3 hi3) (B3 hk3 hi3) (const 2))) pr_nil))
      (Primrec.ite (Primrec.eq.comp hi3 hk3) (const [])
        (pr_cons (pr_zeroId (pr_bin (B3 hj3 hi3) (B3 hj3 hk3) (const 2))) pr_nil))
  have ipart : Primrec fun z : (α × ℕ) × ℕ =>
      [(bin (bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 z.2)
          (bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 z.2) 2,
        bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 z.2),
       (bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 z.2 ++ [(4, 0, 0)],
        bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 z.2)] ++
      (List.range (L z.1.1).P).flatMap fun k =>
        (if z.1.2 = k then [] else [zeroId (bin (bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 z.2)
          (bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) k z.2) 2)]) ++
        (if z.2 = k then [] else [zeroId (bin (bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 z.2)
          (bT (d z.1.1) (p z.1.1) (uq (S z.1.1) (L z.1.1)) z.1.2 k) 2)]) :=
    list_append.comp
      (pr_cons (Primrec.pair (pr_bin (B2 hj2 hi2) (B2 hj2 hi2) (const 2)) (B2 hj2 hi2))
        (pr_cons (Primrec.pair (list_append.comp (B2 hj2 hi2) (const [((4, 0, 0) : MTok)])) (B2 hj2 hi2)) pr_nil))
      (list_flatMap (list_range.comp (pr_P (hL.comp a2))) kpart.to₂)
  have p1 := list_flatMap hq (list_flatMap (list_range.comp (pr_P (hL.comp a1))) ipart.to₂).to₂
  have colT : Primrec fun z : α × ℕ => (sumToks ((List.range (L z.1).P).map fun j =>
      bT (d z.1) (p z.1) (uq (S z.1) (L z.1)) j z.2), ([(1, d z.1, 0)] : List MTok)) :=
    Primrec.pair (sumToks_pr.comp (list_map (list_range.comp (pr_P (hL.comp a1)))
      (B2 hi2 hj2).to₂)) (pr_cons (pr_tok (const 1) (hd.comp a1) (const 0)) pr_nil)
  have rowT : Primrec fun z : α × ℕ => (sumToks ((List.range (L z.1).P).map fun i =>
      bT (d z.1) (p z.1) (uq (S z.1) (L z.1)) z.2 i), ([(1, d z.1, 0)] : List MTok)) :=
    Primrec.pair (sumToks_pr.comp (list_map (list_range.comp (pr_P (hL.comp a1)))
      (B2 hj2 hi2).to₂)) (pr_cons (pr_tok (const 1) (hd.comp a1) (const 0)) pr_nil)
  exact (list_append.comp (list_append.comp p1 (list_map hq colT.to₂)) (list_map hq rowT.to₂)).of_eq
    fun _ => rfl

/-- `entT` is primitive recursive in its arguments. -/
theorem pr_entT {w : α → ℕ → ℕ} (hw : Primrec₂ w) {X : α → List MTok} (hX : Primrec X) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => entT (w a) (X a) (f a) (g a) :=
  pr_bin (pr_bin (list_append.comp (pr_slotTok (hw.comp Primrec.id hf)) (const [((4, 0, 0) : MTok)])) hX (const 2))
    (pr_slotTok (hw.comp Primrec.id hg)) (const 2)

/-- The unit slot `uq (S a) (L a) k` is primitive recursive in `a` and `k`. -/
theorem pr_uq₂ (hS : Primrec S) (hL : Primrec L) : Primrec₂ fun a k => uq (S a) (L a) k :=
  (pr_uq (hS.comp fst) (hL.comp fst) snd).to₂

/-- `uqq` is primitive recursive in its arguments. -/
theorem pr_uqq₂ (hS : Primrec S) (hL : Primrec L) : Primrec₂ fun a k => uqq (S a) (L a) k :=
  (pr_uqq (hS.comp fst) (hL.comp fst) snd).to₂

/-- `mateIds` is primitive recursive in its arguments. -/
theorem pr_mateIds (hS : Primrec S) (hL : Primrec L) (hd : Primrec d) (hp : Primrec p) {Q : α → ℕ}
    (hQ : Primrec Q) {w : α → ℕ → ℕ} (hw : Primrec₂ w) :
    Primrec fun a => mateIds (d a) (p a) (Q a) (L a).P (uq (S a) (L a)) (w a) := by
  have a4 : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hj : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hi : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have ha : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hb : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.2 := snd
  have w4 : Primrec₂ fun (z : (((α × ℕ) × ℕ) × ℕ) × ℕ) (k : ℕ) => w z.1.1.1.1 k := hw.comp (a4.comp fst) snd
  have inner : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      (entT (w z.1.1.1.1) (blockToks (d z.1.1.1.1) (Q z.1.1.1.1) (uq (S z.1.1.1.1) (L z.1.1.1.1) z.1.1.1.2)
        (uq (S z.1.1.1.1) (L z.1.1.1.1) z.1.1.2)) z.1.2 z.2,
       entT (w z.1.1.1.1) (blockToks (d z.1.1.1.1) (p z.1.1.1.1) (uq (S z.1.1.1.1) (L z.1.1.1.1) z.1.1.2)
        (uq (S z.1.1.1.1) (L z.1.1.1.1) z.1.1.1.2)) z.2 z.1.2) :=
    Primrec.pair
      (pr_entT w4 (pr_blockToks (hd.comp a4) (hQ.comp a4) (pr_uq (hS.comp a4) (hL.comp a4) hj)
        (pr_uq (hS.comp a4) (hL.comp a4) hi)) ha hb)
      (pr_entT w4 (pr_blockToks (hd.comp a4) (hp.comp a4) (pr_uq (hS.comp a4) (hL.comp a4) hi)
        (pr_uq (hS.comp a4) (hL.comp a4) hj)) hb ha)
  have hq1 : Primrec fun z : α × ℕ => List.range (L z.1).P := list_range.comp (pr_P (hL.comp fst))
  have hq2 : Primrec fun z : (α × ℕ) × ℕ => List.range (d z.1.1) := list_range.comp (hd.comp (fst.comp fst))
  have hq3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => List.range (d z.1.1.1) :=
    list_range.comp (hd.comp (fst.comp (fst.comp fst)))
  exact (list_flatMap (list_range.comp (pr_P hL)) (list_flatMap hq1 (list_flatMap hq2
    (list_map hq3 inner.to₂).to₂).to₂).to₂).of_eq fun _ => rfl

/-- `cubeSide` is primitive recursive in its arguments. -/
theorem pr_cubeSide (hS : Primrec S) (hL : Primrec L) (hd : Primrec d) {Sl A B y x k l : α → ℕ}
    (hSl : Primrec Sl) (hA : Primrec A) (hB : Primrec B) (hy : Primrec y) (hx : Primrec x) (hk : Primrec k)
    (hl : Primrec l) :
    Primrec fun a => cubeSide (d a) (L a).P (uq (S a) (L a)) (uqq (S a) (L a)) (Sl a) (A a) (B a) (y a) (x a)
      (k a) (l a) := by
  have a1 : Primrec fun z : α × ℕ => z.1 := fst
  have hz : Primrec fun z : α × ℕ => z.2 := snd
  have hP1 := pr_P (hL.comp a1)
  have term : Primrec fun z : α × ℕ =>
      bin (entS (uqq (S z.1) (L z.1)) (Sl z.1) z.2 (y z.1 * (L z.1).P + x z.1))
        (bin (blockToks (d z.1) (A z.1) (uq (S z.1) (L z.1) (k z.1)) (uq (S z.1) (L z.1) (z.2 / (L z.1).P)))
          (blockToks (d z.1) (B z.1) (uq (S z.1) (L z.1) (l z.1)) (uq (S z.1) (L z.1) (z.2 % (L z.1).P))) 2) 3 :=
    pr_bin (pr_entT (pr_uqq₂ (hS.comp a1) (hL.comp a1)) (pr_slotTok (hSl.comp a1)) hz
        (nat_add.comp (nat_mul.comp (hy.comp a1) hP1) (hx.comp a1)))
      (pr_bin (pr_blockToks (hd.comp a1) (hA.comp a1) (pr_uq (hS.comp a1) (hL.comp a1) (hk.comp a1))
          (pr_uq (hS.comp a1) (hL.comp a1) (nat_div.comp hz hP1)))
        (pr_blockToks (hd.comp a1) (hB.comp a1) (pr_uq (hS.comp a1) (hL.comp a1) (hl.comp a1))
          (pr_uq (hS.comp a1) (hL.comp a1) (nat_mod.comp hz hP1))) (const 2)) (const 3)
  exact (sumToks_pr.comp (list_map (list_range.comp (nat_mul.comp (pr_P hL) (pr_P hL))) term.to₂)).of_eq
    fun _ => rfl

/-- `cubeSideR` is primitive recursive in its arguments. -/
theorem pr_cubeSideR (hS : Primrec S) (hL : Primrec L) (hd : Primrec d) {Sl A B y x k l : α → ℕ}
    (hSl : Primrec Sl) (hA : Primrec A) (hB : Primrec B) (hy : Primrec y) (hx : Primrec x) (hk : Primrec k)
    (hl : Primrec l) :
    Primrec fun a => cubeSideR (d a) (L a).P (uq (S a) (L a)) (uqq (S a) (L a)) (Sl a) (A a) (B a) (k a) (l a)
      (y a) (x a) := by
  have a1 : Primrec fun z : α × ℕ => z.1 := fst
  have hz : Primrec fun z : α × ℕ => z.2 := snd
  have hP1 := pr_P (hL.comp a1)
  have term : Primrec fun z : α × ℕ =>
      bin (entS (uqq (S z.1) (L z.1)) (Sl z.1) (k z.1 * (L z.1).P + l z.1) z.2)
        (bin (blockToks (d z.1) (A z.1) (uq (S z.1) (L z.1) (z.2 / (L z.1).P)) (uq (S z.1) (L z.1) (y z.1)))
          (blockToks (d z.1) (B z.1) (uq (S z.1) (L z.1) (z.2 % (L z.1).P)) (uq (S z.1) (L z.1) (x z.1))) 2) 3 :=
    pr_bin (pr_entT (pr_uqq₂ (hS.comp a1) (hL.comp a1)) (pr_slotTok (hSl.comp a1))
        (nat_add.comp (nat_mul.comp (hk.comp a1) hP1) (hl.comp a1)) hz)
      (pr_bin (pr_blockToks (hd.comp a1) (hA.comp a1) (pr_uq (hS.comp a1) (hL.comp a1) (nat_div.comp hz hP1))
          (pr_uq (hS.comp a1) (hL.comp a1) (hy.comp a1)))
        (pr_blockToks (hd.comp a1) (hB.comp a1) (pr_uq (hS.comp a1) (hL.comp a1) (nat_mod.comp hz hP1))
          (pr_uq (hS.comp a1) (hL.comp a1) (hx.comp a1))) (const 2)) (const 3)
  exact (sumToks_pr.comp (list_map (list_range.comp (nat_mul.comp (pr_P hL) (pr_P hL))) term.to₂)).of_eq
    fun _ => rfl

/-- `cubeIds` is primitive recursive in its arguments. -/
theorem pr_cubeIds (hS : Primrec S) (hL : Primrec L) (hd : Primrec d) {A B Sa Sb : α → ℕ}
    (hA : Primrec A) (hB : Primrec B) (hSa : Primrec Sa) (hSb : Primrec Sb) :
    Primrec fun a => cubeIds (d a) (L a).P (uq (S a) (L a)) (uqq (S a) (L a)) (A a) (B a) (Sa a) (Sb a) := by
  have a4 : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hy : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hx : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have hk : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hl : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.2 := snd
  have inner := Primrec.pair
    (pr_cubeSide (hS.comp a4) (hL.comp a4) (hd.comp a4) (hSa.comp a4) (hA.comp a4) (hB.comp a4) hy hx hk hl)
    (pr_cubeSideR (hS.comp a4) (hL.comp a4) (hd.comp a4) (hSb.comp a4) (hB.comp a4) (hA.comp a4) hy hx hk hl)
  have q1 : Primrec fun z : α × ℕ => List.range (L z.1).P := list_range.comp (pr_P (hL.comp fst))
  have q2 : Primrec fun z : (α × ℕ) × ℕ => List.range (L z.1.1).P := list_range.comp (pr_P (hL.comp (fst.comp fst)))
  have q3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => List.range (L z.1.1.1).P :=
    list_range.comp (pr_P (hL.comp (fst.comp (fst.comp fst))))
  exact (list_flatMap (list_range.comp (pr_P hL)) (list_flatMap q1 (list_flatMap q2
    (list_map q3 inner.to₂).to₂).to₂).to₂).of_eq fun _ => rfl

/-- `entX` is primitive recursive in its arguments. -/
theorem pr_entX {w : α → ℕ → ℕ} (hw : Primrec₂ w) {X : α → List MTok} (hX : Primrec X) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => entX (w a) (X a) (f a) (g a) :=
  (pr_entT hw hX hf hg).of_eq fun _ => rfl

/-- `adjT` is primitive recursive in its arguments. -/
theorem pr_adjT (hf : Primrec f) : Primrec fun a => adjT (f a) :=
  list_append.comp (pr_slotTok hf) (const [((4, 0, 0) : MTok)])

/-- `copiesToks` is primitive recursive in its arguments. -/
theorem pr_copiesToks {X : α → List MTok} (hf : Primrec f) (hX : Primrec X) :
    Primrec fun a => copiesToks (f a) (X a) :=
  sumToks_pr.comp (list_map (list_range.comp hf) (hX.comp fst).to₂)

/-- `hadIds` is primitive recursive in its arguments. -/
theorem pr_hadIds (hS : Primrec S) (hL : Primrec L) {H : α → ℕ} (hH : Primrec H) :
    Primrec fun a => hadIds (L a).P (H a) (uq (S a) (L a)) := by
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hi : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hj : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have u2 := pr_uq₂ (hS.comp a2) (hL.comp a2)
  have inner : Primrec fun z : (α × ℕ) × ℕ =>
      (bin (entX (uq (S z.1.1) (L z.1.1)) (slotTok (H z.1.1)) z.1.2 z.2)
        (entX (uq (S z.1.1) (L z.1.1)) (adjT (H z.1.1)) z.2 z.1.2) 2, ([(1, 1, 0)] : List MTok)) :=
    Primrec.pair (pr_bin (pr_entX u2 (pr_slotTok (hH.comp a2)) hi hj) (pr_entX u2 (pr_adjT (hH.comp a2)) hj hi)
      (const 2)) (const _)
  have p1 := list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (pr_P (hL.comp fst)))
    inner.to₂).to₂
  have idq : Primrec fun a => copiesToks (L a).P ([(1, (L a).P, 0)] : List MTok) :=
    pr_copiesToks (pr_P hL) (pr_cons (pr_tok (const 1) (pr_P hL) (const 0)) pr_nil)
  exact (list_append.comp p1 (pr_cons (Primrec.pair (pr_bin (pr_slotTok hH) (pr_adjT hH) (const 2)) idq)
    (pr_cons (Primrec.pair (pr_bin (pr_adjT hH) (pr_slotTok hH) (const 2)) idq) pr_nil))).of_eq fun _ => rfl

/-- `crossIds` is primitive recursive in its arguments. -/
theorem pr_crossIds (hS : Primrec S) (hL : Primrec L) {H Sl : α → ℕ} (hH : Primrec H) (hSl : Primrec Sl) :
    Primrec fun a => crossIds (L a).P (H a) (Sl a) (uq (S a) (L a)) (uqq (S a) (L a)) := by
  have a4 : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hf : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hc : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
  have hy : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hx : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => z.2 := snd
  have hP := pr_P (hL.comp a4)
  have u4 := pr_uq₂ (hS.comp a4) (hL.comp a4)
  have v4 := pr_uqq₂ (hS.comp a4) (hL.comp a4)
  have inner : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      (copiesToks (L z.1.1.1.1).P (entS (uqq (S z.1.1.1.1) (L z.1.1.1.1)) (Sl z.1.1.1.1)
          (z.1.1.1.2 * (L z.1.1.1.1).P + z.1.1.2) (z.1.2 * (L z.1.1.1.1).P + z.2)),
       bin (bin (bin (entX (uq (S z.1.1.1.1) (L z.1.1.1.1)) (slotTok (H z.1.1.1.1)) z.2 z.1.1.2)
          (entX (uq (S z.1.1.1.1) (L z.1.1.1.1)) (adjT (H z.1.1.1.1)) z.1.1.2 z.1.1.1.2) 2)
          (entX (uq (S z.1.1.1.1) (L z.1.1.1.1)) (adjT (H z.1.1.1.1)) z.1.2 z.2) 2)
         (entX (uq (S z.1.1.1.1) (L z.1.1.1.1)) (slotTok (H z.1.1.1.1)) z.1.1.1.2 z.1.2) 2) :=
    Primrec.pair
      (pr_copiesToks hP (pr_entT v4 (pr_slotTok (hSl.comp a4)) (nat_add.comp (nat_mul.comp hf hP) hc)
        (nat_add.comp (nat_mul.comp hy hP) hx)))
      (pr_bin (pr_bin (pr_bin (pr_entX u4 (pr_slotTok (hH.comp a4)) hx hc)
          (pr_entX u4 (pr_adjT (hH.comp a4)) hc hf) (const 2))
          (pr_entX u4 (pr_adjT (hH.comp a4)) hy hx) (const 2))
        (pr_entX u4 (pr_slotTok (hH.comp a4)) hf hy) (const 2))
  have q1 : Primrec fun z : α × ℕ => List.range (L z.1).P := list_range.comp (pr_P (hL.comp fst))
  have q2 : Primrec fun z : (α × ℕ) × ℕ => List.range (L z.1.1).P := list_range.comp (pr_P (hL.comp (fst.comp fst)))
  have q3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => List.range (L z.1.1.1).P :=
    list_range.comp (pr_P (hL.comp (fst.comp (fst.comp fst))))
  exact (list_flatMap (list_range.comp (pr_P hL)) (list_flatMap q1 (list_flatMap q2
    (list_map q3 inner.to₂).to₂).to₂).to₂).of_eq fun _ => rfl

/-- `wbTab` is primitive recursive in its arguments. -/
theorem pr_wbTab {w : α → ℕ → ℕ} (hw : Primrec₂ w) {ls : α → List (ℕ × ℕ)} (hls : Primrec ls) (hq : Primrec f)
    (hj : Primrec g) : Primrec fun a => wbTab (f a) (w a) (ls a) (g a) := by
  have base : Primrec fun a => (List.range (f a)).map fun i => if g a = i then ([(1, 1, 0)] : List MTok)
      else zeroToks 1 :=
    list_map (list_range.comp hq) (Primrec.ite (Primrec.eq.comp (hj.comp fst) snd) (const _) (const _)).to₂
  have step : Primrec₂ fun (a : α) (p : (ℕ × ℕ) × List (List MTok)) => (List.range (f a)).map fun i =>
      sumToks ((List.range (f a)).map fun k => bin (blockToks p.1.1 p.1.2 (w a k) (w a i)) (p.2.getD k []) 3) := by
    have c1 : Primrec fun z : (α × ((ℕ × ℕ) × List (List MTok))) × ℕ => z.1.1 := fst.comp fst
    have c2 : Primrec fun z : ((α × ((ℕ × ℕ) × List (List MTok))) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
    have pp : Primrec fun z : ((α × ((ℕ × ℕ) × List (List MTok))) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
    have inner : Primrec fun z : ((α × ((ℕ × ℕ) × List (List MTok))) × ℕ) × ℕ =>
        bin (blockToks z.1.1.2.1.1 z.1.1.2.1.2 (w z.1.1.1 z.2) (w z.1.1.1 z.1.2)) (z.1.1.2.2.getD z.2 []) 3 :=
      pr_bin (pr_blockToks (fst.comp (fst.comp pp)) (snd.comp (fst.comp pp)) (hw.comp c2 snd)
        (hw.comp c2 (snd.comp fst))) ((list_getD []).comp (snd.comp pp) snd) (const 3)
    exact (list_map (list_range.comp (hq.comp fst)) (sumToks_pr.comp (list_map
      (list_range.comp (hq.comp c1)) inner.to₂)).to₂).to₂
  exact (list_foldr hls base step).of_eq fun _ => rfl

/-- `rowToks` is primitive recursive in its arguments. -/
theorem pr_rowToks (hf : Primrec f) (hg : Primrec g) : Primrec fun a => rowToks (f a) (g a) :=
  pr_bin (list_append.comp (pr_slotTok hf) (const [((4, 0, 0) : MTok)])) (pr_slotTok hg) (const 2)

/-- `natIds` is primitive recursive in its arguments. -/
theorem pr_natIds (hS : Primrec S) (hL : Primrec L) {ls : α → List (ℕ × ℕ)} (hls : Primrec ls) {t : α → ℕ}
    (ht : Primrec t) : Primrec fun a => natIds (q := (L a).P) (u := uq (S a) (L a)) (ls a) (t a) := by
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hj : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hi : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have tab : ∀ {r : (α × ℕ) × ℕ → ℕ}, Primrec r → Primrec fun z =>
      wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) (r z) :=
    fun hr => pr_wbTab (pr_uq₂ (hS.comp a2) (hL.comp a2)) (hls.comp a2) (pr_P (hL.comp a2)) hr
  have inner : Primrec fun z : (α × ℕ) × ℕ =>
      if z.1.2 = z.2 then (bin ((wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.2).getD z.2 [])
        (slotTok (t z.1.1)) 2, slotTok (t z.1.1))
      else zeroId (bin ((wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.1.2).getD z.2 [])
        (slotTok (t z.1.1)) 2) :=
    Primrec.ite (Primrec.eq.comp hj hi)
      (Primrec.pair (pr_bin ((list_getD []).comp (tab hi) hi) (pr_slotTok (ht.comp a2)) (const 2))
        (pr_slotTok (ht.comp a2)))
      (pr_zeroId (pr_bin ((list_getD []).comp (tab hj) hi) (pr_slotTok (ht.comp a2)) (const 2)))
  refine (list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (pr_P (hL.comp fst)))
    inner.to₂).to₂).of_eq fun a => ?_
  rw [natIds_eq]

/-- `ownIds` is primitive recursive in its arguments. -/
theorem pr_ownIds (hS : Primrec S) (hL : Primrec L) {ls : α → List (ℕ × ℕ)} (hls : Primrec ls) {D : α → ℕ}
    (hD : Primrec D) : Primrec fun a => ownIds (q := (L a).P) (u := uq (S a) (L a)) (ls a) (D a) := by
  have a2 : Primrec fun z : (α × ℕ) × ℕ => z.1.1 := fst.comp fst
  have hj : Primrec fun z : (α × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hi : Primrec fun z : (α × ℕ) × ℕ => z.2 := snd
  have tab := pr_wbTab (pr_uq₂ (hS.comp a2) (hL.comp a2)) (hls.comp a2) (pr_P (hL.comp a2)) hj
  have row := pr_rowToks (pr_uq (hS.comp a2) (hL.comp a2) hj) (hD.comp a2)
  have inner : Primrec fun z : (α × ℕ) × ℕ =>
      if z.1.2 = z.2 then (bin (rowToks (uq (S z.1.1) (L z.1.1) z.1.2) (D z.1.1))
          ((wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.1.2).getD z.1.2 []) 2,
        rowToks (uq (S z.1.1) (L z.1.1) z.1.2) (D z.1.1))
      else zeroId (bin (rowToks (uq (S z.1.1) (L z.1.1) z.1.2) (D z.1.1))
        ((wbTab (L z.1.1).P (uq (S z.1.1) (L z.1.1)) (ls z.1.1) z.1.2).getD z.2 []) 2) :=
    Primrec.ite (Primrec.eq.comp hj hi)
      (Primrec.pair (pr_bin row ((list_getD []).comp tab hj) (const 2)) row)
      (pr_zeroId (pr_bin row ((list_getD []).comp tab hi) (const 2)))
  refine (list_flatMap (list_range.comp (pr_P hL)) (list_map (list_range.comp (pr_P (hL.comp fst)))
    inner.to₂).to₂).of_eq fun a => ?_
  rw [ownIds_eq]

/-- The two opposite-square identity lists as primitive recursive functions, one generic form. -/
theorem pr_oppGen (hS : Primrec S) (hL : Primrec L) {ls : α → List (ℕ × ℕ)} (hls : Primrec ls) {D : α → ℕ}
    (hD : Primrec D) {κ : α × ℕ × ℕ × ℕ → ℕ → List MTok} (hκ : Primrec₂ κ)
    {c' a' b' : ℕ × ℕ × ℕ → ℕ} (hc' : Primrec c') (ha' : Primrec a') (hb' : Primrec b') :
    Primrec fun a => (List.range (L a).P).flatMap fun x => (List.range (L a).P).flatMap fun f =>
      (List.range (L a).P).map fun c =>
        (sumToks ((List.range (L a).P).map fun y => bin (κ (a, x, f, c) y) (rowToks (uq (S a) (L a) y) (D a)) 3),
          bin (rowToks (uq (S a) (L a) (c' (x, f, c))) (D a))
            ((wbTab (L a).P (uq (S a) (L a)) (ls a) (a' (x, f, c))).getD (b' (x, f, c)) []) 2) := by
  have a3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
  have tup : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => (z.1.1.2, z.1.2, z.2) :=
    Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (snd.comp fst) snd)
  have u3 := pr_uq₂ (hS.comp a3) (hL.comp a3)
  have lhs : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => sumToks ((List.range (L z.1.1.1).P).map fun y =>
      bin (κ (z.1.1.1, z.1.1.2, z.1.2, z.2) y) (rowToks (uq (S z.1.1.1) (L z.1.1.1) y) (D z.1.1.1)) 3) :=
    sumToks_pr.comp (list_map (list_range.comp (pr_P (hL.comp a3)))
      (pr_bin (hκ.comp (Primrec.pair (a3.comp fst) (tup.comp fst)) snd)
        (pr_rowToks (u3.comp (fst) snd) (hD.comp (a3.comp fst))) (const 3)).to₂)
  have rhs : Primrec fun z : ((α × ℕ) × ℕ) × ℕ =>
      bin (rowToks (uq (S z.1.1.1) (L z.1.1.1) (c' (z.1.1.2, z.1.2, z.2))) (D z.1.1.1))
        ((wbTab (L z.1.1.1).P (uq (S z.1.1.1) (L z.1.1.1)) (ls z.1.1.1) (a' (z.1.1.2, z.1.2, z.2))).getD
          (b' (z.1.1.2, z.1.2, z.2)) []) 2 :=
    pr_bin (pr_rowToks (pr_uq (hS.comp a3) (hL.comp a3) (hc'.comp tup)) (hD.comp a3))
      ((list_getD []).comp (pr_wbTab u3 (hls.comp a3) (pr_P (hL.comp a3)) (ha'.comp tup)) (hb'.comp tup))
      (const 2)
  have q1 : Primrec fun z : α × ℕ => List.range (L z.1).P := list_range.comp (pr_P (hL.comp fst))
  have q2 : Primrec fun z : (α × ℕ) × ℕ => List.range (L z.1.1).P := list_range.comp (pr_P (hL.comp (fst.comp fst)))
  exact (list_flatMap (list_range.comp (pr_P hL)) (list_flatMap q1
    (list_map q2 (Primrec.pair lhs rhs).to₂).to₂).to₂).of_eq fun _ => rfl

/-- `oppIdsR` is primitive recursive in its arguments. -/
theorem pr_oppIdsR (hS : Primrec S) (hL : Primrec L) {ls : α → List (ℕ × ℕ)} (hls : Primrec ls) {D Sl : α → ℕ}
    (hD : Primrec D) (hSl : Primrec Sl) :
    Primrec fun a => oppIdsR (L a).P (uq (S a) (L a)) (uqq (S a) (L a)) (Sl a) (D a) (ls a) := by
  have hκ : Primrec₂ fun (z : α × ℕ × ℕ × ℕ) (y : ℕ) =>
      entX (uqq (S z.1) (L z.1)) (adjT (Sl z.1)) (z.2.2.2 * (L z.1).P + z.2.2.1) (z.2.1 * (L z.1).P + y) :=
    (pr_entX (pr_uqq₂ (hS.comp (fst.comp fst)) (hL.comp (fst.comp fst))) (pr_adjT (hSl.comp (fst.comp fst)))
      (nat_add.comp (nat_mul.comp (snd.comp (snd.comp (snd.comp fst))) (pr_P (hL.comp (fst.comp fst))))
        (fst.comp (snd.comp (snd.comp fst))))
      (nat_add.comp (nat_mul.comp (fst.comp (snd.comp fst)) (pr_P (hL.comp (fst.comp fst)))) snd)).to₂
  refine (pr_oppGen hS hL hls hD hκ (c' := fun t => t.2.2) (a' := fun t => t.2.1) (b' := fun t => t.1)
    (snd.comp snd) (fst.comp snd) fst).of_eq fun a => ?_
  unfold oppIdsR
  refine List.flatMap_congr fun x hx => List.flatMap_congr fun f _ => List.map_congr_left fun c _ => ?_
  rw [oppId_eq _ _ _ _ _ (List.mem_range.1 hx)]

/-- `oppIdsL` is primitive recursive in its arguments. -/
theorem pr_oppIdsL (hS : Primrec S) (hL : Primrec L) {ls : α → List (ℕ × ℕ)} (hls : Primrec ls) {D Sl : α → ℕ}
    (hD : Primrec D) (hSl : Primrec Sl) :
    Primrec fun a => oppIdsL (L a).P (uq (S a) (L a)) (uqq (S a) (L a)) (Sl a) (D a) (ls a) := by
  have hκ : Primrec₂ fun (z : α × ℕ × ℕ × ℕ) (x : ℕ) =>
      entS (uqq (S z.1) (L z.1)) (Sl z.1) (z.2.2.1 * (L z.1).P + z.2.2.2) (z.2.1 * (L z.1).P + x) :=
    (pr_entT (pr_uqq₂ (hS.comp (fst.comp fst)) (hL.comp (fst.comp fst))) (pr_slotTok (hSl.comp (fst.comp fst)))
      (nat_add.comp (nat_mul.comp (fst.comp (snd.comp (snd.comp fst))) (pr_P (hL.comp (fst.comp fst))))
        (snd.comp (snd.comp (snd.comp fst))))
      (nat_add.comp (nat_mul.comp (fst.comp (snd.comp fst)) (pr_P (hL.comp (fst.comp fst)))) snd)).to₂
  refine (pr_oppGen hS hL hls hD hκ (c' := fun t => t.2.1) (a' := fun t => t.2.2) (b' := fun t => t.1)
    (fst.comp snd) (snd.comp snd) fst).of_eq fun a => ?_
  unfold oppIdsL
  refine List.flatMap_congr fun y hy => List.flatMap_congr fun f _ => List.map_congr_left fun c _ => ?_
  rw [oppId_eq _ _ _ _ _ (List.mem_range.1 hy)]

/-! ### The roles -/

/-- The function `header2` is primitive recursive. -/
theorem header2_primrec : Primrec header2 :=
  (snd.comp (snd.comp (list_headI.comp (fst.comp ((list_getD ([], [])).comp (pr_extra Primrec.id)
    (const 1)))))).of_eq fun s => (header2_eq s).symm

/-- The function `rolesOf` is primitive recursive. -/
theorem rolesOf_primrec : Primrec rolesOf :=
  (option_getD.comp (Primrec.decode.comp header2_primrec) (const default)).of_eq fun _ => rfl

variable {R : α → EvenRoles} (hR : Primrec R)
include hR

/-- `letters` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_letters : Primrec fun a => (R a).letters := fst.comp hR
/-- `units` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_units : Primrec fun a => (R a).units := fst.comp (snd.comp hR)
/-- `hslot` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_hslot : Primrec fun a => (R a).hslot := fst.comp (snd.comp (snd.comp hR))
/-- `cross` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_cross : Primrec fun a => (R a).cross := fst.comp (snd.comp (snd.comp (snd.comp hR)))
/-- `coupons` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_coupons : Primrec fun a => (R a).coupons := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hR))))
/-- `decoders` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_decoders : Primrec fun a => (R a).decoders := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hR))))

/-- `letter` is primitive recursive in its arguments. -/
theorem pr_letter (hf : Primrec f) : Primrec fun a => (R a).letter (f a) :=
  (list_getD default).comp (pr_letters hR) hf

/-- `dim` is primitive recursive in its arguments. -/
theorem pr_rdim (hf : Primrec f) : Primrec fun a => (R a).dim (f a) := fst.comp (pr_letter hR hf)

/-- `crossSlot` is primitive recursive in its arguments. -/
theorem pr_crossSlot (hf : Primrec f) : Primrec fun a => (R a).crossSlot (f a) :=
  (list_getD 0).comp (pr_cross hR) hf

/-- `slot` is primitive recursive in its arguments. -/
theorem pr_rslot {sh : α → Bool} {x : α → SymPlGH.Record.Direct.Letter} (hsh : Primrec sh) (hx : Primrec x) :
    Primrec fun a => (R a).slot (sh a) (x a) := by
  have le := pr_letter hR (fst.comp hx)
  refine (Primrec.cond hsh (Primrec.cond (snd.comp hx) (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp le)))))
      (fst.comp (snd.comp (snd.comp (snd.comp le)))))
    (Primrec.cond (snd.comp hx) (fst.comp (snd.comp (snd.comp le))) (fst.comp (snd.comp le)))).of_eq fun a => ?_
  rw [slot_eq]

/-- `unitSlots` is primitive recursive in its arguments. -/
theorem pr_unitSlots (hd : Primrec d) (hf : Primrec f) : Primrec fun a => (R a).unitSlots (d a) (f a) := by
  have hfind : Primrec fun a => (R a).units.find? fun e => decide (e.1 = d a) := by
    refine (list_foldr (pr_units hR) (const (none : Option (ℕ × List ℕ)))
      (Primrec.ite (Primrec.eq.comp (fst.comp (fst.comp snd)) (hd.comp fst))
        (option_some.comp (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => ?_
    rw [find?_eq_foldr]
    simp
  exact ((list_getD 0).comp (option_getD.comp (option_map hfind (snd.comp snd).to₂) (const []))
    hf).of_eq fun _ => rfl

/-- `lettersOf` is primitive recursive in its arguments. -/
theorem pr_lettersOf {sh : α → Bool} {W : α → List SymPlGH.Record.Direct.Letter} (hsh : Primrec sh)
    (hW : Primrec W) : Primrec fun a => lettersOf (R a).dim ((R a).slot (sh a)) (W a) :=
  list_map hW (Primrec.pair (pr_rdim (hR.comp fst) (fst.comp snd)) (pr_rslot (hR.comp fst) (hsh.comp fst) snd)).to₂

/-- `dimsOf` is primitive recursive in its arguments. -/
theorem pr_dimsOf {W : α → List SymPlGH.Record.Direct.Letter} (hW : Primrec W) :
    Primrec fun a => dimsOf (R a).dim (W a) :=
  list_map hW (pr_rdim (hR.comp fst) (fst.comp snd)).to₂

omit hR in
/-- `slotSizeB` is primitive recursive in its arguments. -/
theorem pr_slotSizeB (hS : Primrec S) {k r c : α → ℕ} (hk : Primrec k) (hr : Primrec r) (hc : Primrec c) :
    Primrec fun a => slotSizeB (S a) (k a) (r a) (c a) :=
  Primrec.and.comp (Primrec.and.comp (nat_lt.decide.comp hk (list_length.comp (pr_mats hS)))
    (Primrec.eq.decide.comp (pr_rows hS hk) hr)) (Primrec.eq.decide.comp (pr_cols hS hk) hc)

omit hR in
/-- `unitSlotB` is primitive recursive in its arguments. -/
theorem pr_unitSlotB (hS : Primrec S) {k : α → ℕ} (hk : Primrec k) (hd : Primrec d) (hf : Primrec f) :
    Primrec fun a => unitSlotB (S a) (k a) (d a) (f a) :=
  Primrec.and.comp (nat_lt.decide.comp hk (list_length.comp (pr_mats hS)))
    (Primrec.eq.decide.comp ((list_getD (0, 0, none)).comp (pr_mats hS) hk)
      (Primrec.pair hd (Primrec.pair (const 1) (option_some.comp (unitLit_pr.comp hd hf)))))

/-- `roleIds` is primitive recursive in its arguments. -/
theorem pr_roleIds (hS : Primrec S) (hL : Primrec L) : Primrec fun a => roleIds (S a) (L a) (R a) := by
  -- the letters
  have c1 : Primrec fun z : α × RoleLetter => z.1 := fst
  have e : Primrec fun z : α × RoleLetter => z.2 := snd
  have hd := fst.comp e
  have pL := fst.comp (snd.comp e)
  have qL := fst.comp (snd.comp (snd.comp e))
  have pR := fst.comp (snd.comp (snd.comp (snd.comp e)))
  have qR := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp e))))
  have sA := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp e)))))
  have sB := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp e)))))
  have S1 := hS.comp c1
  have L1 := hL.comp c1
  have R1 := hR.comp c1
  have hw : Primrec₂ fun (z : α × RoleLetter) (k : ℕ) => (R z.1).unitSlots z.2.1 k :=
    (pr_unitSlots (hR.comp (fst.comp fst)) (fst.comp (snd.comp fst)) snd).to₂
  have letterTerm : Primrec fun z : α × RoleLetter =>
      magicIds z.2.1 z.2.2.1 (L z.1).P (uq (S z.1) (L z.1)) ++ magicIds z.2.1 z.2.2.2.1 (L z.1).P (uq (S z.1) (L z.1)) ++
      magicIds z.2.1 z.2.2.2.2.1 (L z.1).P (uq (S z.1) (L z.1)) ++
      magicIds z.2.1 z.2.2.2.2.2.1 (L z.1).P (uq (S z.1) (L z.1)) ++
      mateIds z.2.1 z.2.2.1 z.2.2.2.1 (L z.1).P (uq (S z.1) (L z.1)) ((R z.1).unitSlots z.2.1) ++
      mateIds z.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 (L z.1).P (uq (S z.1) (L z.1)) ((R z.1).unitSlots z.2.1) ++
      cubeIds z.2.1 (L z.1).P (uq (S z.1) (L z.1)) (uqq (S z.1) (L z.1)) z.2.2.1 z.2.2.2.2.1
        ((R z.1).crossSlot z.2.2.2.2.2.2.1) ((R z.1).crossSlot z.2.2.2.2.2.2.2) :=
    list_append.comp (list_append.comp (list_append.comp (list_append.comp (list_append.comp (list_append.comp
      (pr_magicIds S1 L1 hd pL) (pr_magicIds S1 L1 hd qL)) (pr_magicIds S1 L1 hd pR)) (pr_magicIds S1 L1 hd qR))
      (pr_mateIds S1 L1 hd pL qL hw)) (pr_mateIds S1 L1 hd pR qR hw))
      (pr_cubeIds S1 L1 hd pL pR (pr_crossSlot R1 sA) (pr_crossSlot R1 sB))
  have part1 := list_flatMap (pr_letters hR) letterTerm.to₂
  -- the coupons
  have cpn : Primrec fun z : α × RoleCoupon => z.2 := snd
  have couponTerm : Primrec fun z : α × RoleCoupon =>
      (if z.2.2.2.2.1 = true then natIds (q := (L z.1).P) (u := uq (S z.1) (L z.1))
          (lettersOf (R z.1).dim ((R z.1).slot false) z.2.2.1) z.2.2.2.1 else []) ++
      (if z.2.2.2.2.2 = true then natIds (q := (L z.1).P) (u := uq (S z.1) (L z.1))
          (lettersOf (R z.1).dim ((R z.1).slot true) z.2.2.1) z.2.2.2.1 else []) :=
    list_append.comp
      (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp (snd.comp (snd.comp cpn)))) (const true))
        (pr_natIds (hS.comp fst) (hL.comp fst) (pr_lettersOf (hR.comp fst) (const false) (fst.comp (snd.comp cpn)))
          (fst.comp (snd.comp (snd.comp cpn)))) (const []))
      (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp (snd.comp (snd.comp cpn)))) (const true))
        (pr_natIds (hS.comp fst) (hL.comp fst) (pr_lettersOf (hR.comp fst) (const true) (fst.comp (snd.comp cpn)))
          (fst.comp (snd.comp (snd.comp cpn)))) (const []))
  have part4 := list_flatMap (pr_coupons hR) couponTerm.to₂
  -- the decoders
  have dc : Primrec fun z : α × RoleDecoder => z.2 := snd
  have decTerm : Primrec fun z : α × RoleDecoder =>
      ownIds (q := (L z.1).P) (u := uq (S z.1) (L z.1)) (lettersOf (R z.1).dim ((R z.1).slot z.2.2.1) z.2.2.2.1)
        z.2.2.2.2 ++
      if z.2.2.1 = true then oppIdsR (L z.1).P (uq (S z.1) (L z.1)) (uqq (S z.1) (L z.1)) ((R z.1).crossSlot 1)
        z.2.2.2.2 (lettersOf (R z.1).dim ((R z.1).slot false) z.2.2.2.1)
      else oppIdsL (L z.1).P (uq (S z.1) (L z.1)) (uqq (S z.1) (L z.1)) ((R z.1).crossSlot 1) z.2.2.2.2
        (lettersOf (R z.1).dim ((R z.1).slot true) z.2.2.2.1) :=
    list_append.comp
      (pr_ownIds (hS.comp fst) (hL.comp fst) (pr_lettersOf (hR.comp fst) (fst.comp (snd.comp dc))
        (fst.comp (snd.comp (snd.comp dc)))) (snd.comp (snd.comp (snd.comp dc))))
      (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp dc)) (const true))
        (pr_oppIdsR (hS.comp fst) (hL.comp fst) (pr_lettersOf (hR.comp fst) (const false)
          (fst.comp (snd.comp (snd.comp dc)))) (snd.comp (snd.comp (snd.comp dc)))
          (pr_crossSlot (hR.comp fst) (const 1)))
        (pr_oppIdsL (hS.comp fst) (hL.comp fst) (pr_lettersOf (hR.comp fst) (const true)
          (fst.comp (snd.comp (snd.comp dc)))) (snd.comp (snd.comp (snd.comp dc)))
          (pr_crossSlot (hR.comp fst) (const 1))))
  have part5 := list_flatMap (pr_decoders hR) decTerm.to₂
  exact (list_append.comp (list_append.comp (list_append.comp (list_append.comp part1
    (pr_hadIds hS hL (pr_hslot hR))) (pr_crossIds hS hL (pr_hslot hR) (pr_crossSlot hR (const 1)))) part4)
    part5).of_eq fun _ => rfl

/-- `rolesOK` is primitive recursive in its arguments. -/
theorem pr_rolesOK (hS : Primrec S) (hL : Primrec L) : Primrec fun a => rolesOK (S a) (L a) (R a) := by
  have c1 : Primrec fun z : α × RoleLetter => z.1 := fst
  have e : Primrec fun z : α × RoleLetter => z.2 := snd
  have hd := fst.comp e
  have P1 := pr_P (hL.comp c1)
  have sz : ∀ {k : α × RoleLetter → ℕ}, Primrec k → Primrec fun z : α × RoleLetter =>
      slotSizeB (S z.1) (k z) (z.2.1 * (L z.1).P) ((L z.1).P * z.2.1) :=
    fun hk => pr_slotSizeB (hS.comp c1) hk (nat_mul.comp hd P1) (nat_mul.comp P1 hd)
  have szq : ∀ {k : α × RoleLetter → ℕ}, Primrec k → Primrec fun z : α × RoleLetter =>
      slotSizeB (S z.1) (k z) ((L z.1).P * (L z.1).P) ((L z.1).P * (L z.1).P) :=
    fun hk => pr_slotSizeB (hS.comp c1) hk (nat_mul.comp P1 P1) (nat_mul.comp P1 P1)
  have units : Primrec fun z : α × RoleLetter => (List.range z.2.1).all fun a =>
      unitSlotB (S z.1) ((R z.1).unitSlots z.2.1 a) z.2.1 a :=
    primrec_all (list_range.comp hd) (pr_unitSlotB (hS.comp (c1.comp fst))
      (pr_unitSlots (hR.comp (c1.comp fst)) (hd.comp fst) snd) (hd.comp fst) snd).to₂
  have letterOK : Primrec fun z : α × RoleLetter =>
      slotSizeB (S z.1) z.2.2.1 (z.2.1 * (L z.1).P) ((L z.1).P * z.2.1) &&
      slotSizeB (S z.1) z.2.2.2.1 (z.2.1 * (L z.1).P) ((L z.1).P * z.2.1) &&
      slotSizeB (S z.1) z.2.2.2.2.1 (z.2.1 * (L z.1).P) ((L z.1).P * z.2.1) &&
      slotSizeB (S z.1) z.2.2.2.2.2.1 (z.2.1 * (L z.1).P) ((L z.1).P * z.2.1) &&
      ((List.range z.2.1).all fun a => unitSlotB (S z.1) ((R z.1).unitSlots z.2.1 a) z.2.1 a) &&
      slotSizeB (S z.1) ((R z.1).crossSlot z.2.2.2.2.2.2.1) ((L z.1).P * (L z.1).P) ((L z.1).P * (L z.1).P) &&
      slotSizeB (S z.1) ((R z.1).crossSlot z.2.2.2.2.2.2.2) ((L z.1).P * (L z.1).P) ((L z.1).P * (L z.1).P) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (sz (fst.comp (snd.comp e))) (sz (fst.comp (snd.comp (snd.comp e)))))
      (sz (fst.comp (snd.comp (snd.comp (snd.comp e)))))) (sz (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp e)))))))
      units) (szq (pr_crossSlot (hR.comp c1) (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp e)))))))))
      (szq (pr_crossSlot (hR.comp c1) (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp e))))))))
  have letLt : ∀ {β : Type} [Primcodable β] {W : α × β → List SymPlGH.Record.Direct.Letter}, Primrec W →
      Primrec fun z : α × β => (W z).all fun x => decide (x.1 < (R z.1).letters.length) :=
    fun hW => primrec_all hW (nat_lt.decide.comp (fst.comp snd) (list_length.comp (pr_letters (hR.comp (fst.comp fst))))).to₂
  have couponOK : Primrec fun z : α × RoleCoupon =>
      slotSizeB (S z.1) z.2.2.2.1 (dimsOf (R z.1).dim z.2.2.1).prod 1 &&
      z.2.2.1.all fun x => decide (x.1 < (R z.1).letters.length) :=
    Primrec.and.comp (pr_slotSizeB (hS.comp fst) (fst.comp (snd.comp (snd.comp snd)))
      (list_prod_pr.comp (pr_dimsOf (hR.comp fst) (fst.comp (snd.comp snd)))) (const 1))
      (letLt (fst.comp (snd.comp snd)))
  have decOK : Primrec fun z : α × RoleDecoder =>
      slotSizeB (S z.1) z.2.2.2.2 (L z.1).P (dimsOf (R z.1).dim z.2.2.2.1).prod &&
      z.2.2.2.1.all fun x => decide (x.1 < (R z.1).letters.length) :=
    Primrec.and.comp (pr_slotSizeB (hS.comp fst) (snd.comp (snd.comp (snd.comp snd))) (pr_P (hL.comp fst))
      (list_prod_pr.comp (pr_dimsOf (hR.comp fst) (fst.comp (snd.comp (snd.comp snd))))))
      (letLt (fst.comp (snd.comp (snd.comp snd))))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (nat_lt.decide.comp (const 0) (pr_P hL)) (primrec_all (pr_letters hR) letterOK.to₂))
    (pr_slotSizeB hS (pr_hslot hR) (pr_P hL) (pr_P hL)))
    (pr_slotSizeB hS (pr_crossSlot hR (const 1)) (nat_mul.comp (pr_P hL) (pr_P hL)) (nat_mul.comp (pr_P hL) (pr_P hL))))
    (primrec_all (pr_coupons hR) couponOK.to₂)) (primrec_all (pr_decoders hR) decOK.to₂)).of_eq fun _ => rfl

end Gen

/-- **The identities of Theorem 42.1 are primitive recursive** in the shape and the layout. -/
theorem moreOf_primrec : Primrec fun x : Shape × EvenLayout => moreOf default none x.1 x.2 := by
  have hR := rolesOf_primrec.comp (fst : Primrec fun x : Shape × EvenLayout => x.1)
  exact (Primrec.ite (Primrec.eq.comp (pr_rolesOK hR fst snd) (const true)) (pr_roleIds hR fst snd)
    (const [badId])).of_eq fun _ => rfl

/-- **The identities of Theorem 42.1 are computable** (the hypothesis `hmore` of `evenValid_computable`). -/
theorem moreOf_computable :
    Computable fun x : SheetCode × Option SymPlGH.Decision.Branch.CycCode × Shape × EvenLayout =>
      moreOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (moreOf_primrec.to_comp.comp (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
    (Computable.snd.comp (Computable.snd.comp Computable.snd)))).of_eq fun _ => rfl












end SymPlGH.Decision.Even.Cert
