module

public import SymPlGH.Decision.Even.CertValid
public import SymPlGH.Decision.Compile.Bal.WithMEPrimrec

/-!
# The augmented sentence of an even certificate is computable

Theorem 42.2 with Theorem 45.2 (the interval closure stabilizes in at most
the dimension of its direct sum of spaces, so it too can be unrolled at a given shape). The augmented
shape `evenAug s lay` (the interval calculation of Section 42 adjoined as unknown lists, coefficients,
unit columns, closure identities and test identities) is built from the integer data of the shape and
its layout by list operations (ranges, maps, concatenations, filters, index search and arithmetic), so
it is primitive recursive in the pair (`evenAug_primrec`), and with the computable layout of the header
the map `s ↦ evenAug s (layOf s)` is computable (`evenAug_layOf_computable`, the hypothesis `haug` of
`evenSpecA`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run Primrec

section Gen

variable {α : Type} [Primcodable α] {S : α → Shape} {L : α → EvenLayout} {f g h : α → ℕ}
  {T : α → Key} {m l : α → List ℕ}

/-- The tails of a list are computed by a right fold. -/
theorem list_tails_eq {β : Type} (l : List β) :
    l.tails = l.foldr (fun a acc => (a :: acc.headI) :: acc) [[]] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.tails_cons, List.foldr_cons, ← ih]
    cases l <;> rfl

/-- `tails` is primitive recursive as a function of the tuple of its arguments. -/
theorem list_tails_pr : Primrec (@List.tails ℕ) :=
  (list_foldr Primrec.id (const [[]])
    (list_cons.comp (list_cons.comp (fst.comp snd) (list_headI.comp (snd.comp snd)
      )) (snd.comp snd)).to₂).of_eq fun l => (list_tails_eq l).symm

/-- `names` is primitive recursive in its arguments. -/
theorem pr_names (hS : Primrec S) : Primrec fun a => names (S a) := list_range.comp (succ.comp (pr_nrem hS))

/-- `fills` is primitive recursive in its arguments. -/
theorem pr_fills (hL : Primrec L) : Primrec fun a => (L a).fills :=
  list_cons.comp (const []) (list_flatMap (pr_pieces hL) (list_tails_pr.comp (fst.comp (snd.comp snd))).to₂)

/-- `dimC` is primitive recursive in its arguments. -/
theorem pr_dimC (hS : Primrec S) (hf : Primrec f) : Primrec fun a => dimC (S a) (f a) :=
  (Primrec.ite (c := fun a => f a = 0) (Primrec.eq.comp hf (const 0)) (const 1)
    (pr_dim hS (nat_sub.comp hf (const 1)))).of_eq fun _ => rfl

/-- `keys` is primitive recursive in its arguments. -/
theorem pr_keys (hS : Primrec S) (hL : Primrec L) : Primrec fun a => keys (S a) (L a) := by
  have hK : Primrec fun a => List.range (L a).kinds.length := list_range.comp (list_length.comp (pr_kinds hL))
  have b1 : Primrec fun a => (List.range (L a).kinds.length).flatMap fun k =>
      (names (S a)).map fun i => ((0, k, [], i, 0) : Key) :=
    list_flatMap hK (list_map (pr_names (hS.comp fst))
      (Primrec.pair (const 0) (Primrec.pair (snd.comp fst) (Primrec.pair (const []) (Primrec.pair snd
        (const 0))))).to₂).to₂
  have b2 : Primrec fun a => (L a).fills.flatMap fun l => (names (S a)).map fun i => ((1, 0, l, i, 0) : Key) :=
    list_flatMap (pr_fills hL) (list_map (pr_names (hS.comp fst))
      (Primrec.pair (const 1) (Primrec.pair (const 0) (Primrec.pair (snd.comp fst) (Primrec.pair snd
        (const 0))))).to₂).to₂
  have b3 : Primrec fun a => (List.range (L a).kinds.length).flatMap fun k => (names (S a)).flatMap fun i =>
      (names (S a)).map fun j => ((2, k, [], i, j) : Key) :=
    list_flatMap hK (list_flatMap (pr_names (hS.comp fst)) (list_map (pr_names (hS.comp (fst.comp fst)))
      (Primrec.pair (const 2) (Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (const [])
        (Primrec.pair (snd.comp fst) snd)))).to₂).to₂).to₂
  have b4 : Primrec fun a => (L a).fills.flatMap fun l => (names (S a)).flatMap fun i =>
      (names (S a)).map fun j => ((3, 0, l, i, j) : Key) :=
    list_flatMap (pr_fills hL) (list_flatMap (pr_names (hS.comp fst)) (list_map (pr_names (hS.comp (fst.comp fst)))
      (Primrec.pair (const 3) (Primrec.pair (const 0) (Primrec.pair (snd.comp (fst.comp fst))
        (Primrec.pair (snd.comp fst) snd)))).to₂).to₂).to₂
  exact (list_append.comp (list_append.comp (list_append.comp b1 b2) b3) b4).of_eq fun _ => rfl

/-- `rowsK` is primitive recursive in its arguments. -/
theorem pr_rowsK (hS : Primrec S) (hL : Primrec L) (hT : Primrec T) : Primrec fun a => rowsK (S a) (L a) (T a) :=
  (Primrec.ite (c := fun a => (T a).1 < 2) (nat_lt.comp (fst.comp hT) (const 2))
    (pr_dimC hS (fst.comp (snd.comp (snd.comp (snd.comp hT)))))
    (nat_mul.comp (pr_dimC hS (fst.comp (snd.comp (snd.comp (snd.comp hT)))))
      (nat_mul.comp (pr_P hL) (pr_dimC hS (snd.comp (snd.comp (snd.comp (snd.comp hT)))))))).of_eq fun _ => rfl

/-- `colsK` is primitive recursive in its arguments. -/
theorem pr_colsK (hS : Primrec S) (hL : Primrec L) (hT : Primrec T) : Primrec fun a => colsK (S a) (L a) (T a) :=
  (Primrec.ite (c := fun a => (T a).1 % 2 = 0) (Primrec.eq.comp (nat_mod.comp (fst.comp hT) (const 2)) (const 0))
    (pr_kd hL (fst.comp (snd.comp hT))) (pr_sigSz hS hL (fst.comp (snd.comp (snd.comp hT))))).of_eq fun _ => rfl

/-- `nOf` is primitive recursive in its arguments. -/
theorem pr_nOf (hS : Primrec S) (hL : Primrec L) (hT : Primrec T) : Primrec fun a => nOf (S a) (L a) (T a) :=
  nat_mul.comp (pr_rowsK hS hL hT) (pr_colsK hS hL hT)

/-- `wid` is primitive recursive in its arguments. -/
theorem pr_wid (hS : Primrec S) (hL : Primrec L) : Primrec fun a => wid (S a) (L a) :=
  list_foldr (list_map (pr_keys hS hL) (pr_nOf (hS.comp fst) (hL.comp fst) snd).to₂) (const 0)
    (nat_max.comp (fst.comp snd) (snd.comp snd)).to₂

/-- `base` is primitive recursive in its arguments. -/
theorem pr_base (hS : Primrec S) : Primrec fun a => base (S a) := list_length.comp (pr_mats hS)

/-- The index of a key does not depend on the choice of equality instance. -/
theorem idxOf_key_eq (t : Key) (l : List Key) :
    @List.idxOf Key instBEqOfDecidableEq t l = @List.idxOf Key instBEqProd t l := by
  congr 1; exact lawful_beq_subsingleton _ _

/-- The position `List.idxOf` of the key `K a` in the key list `T a` is primitive recursive in `a`. -/
theorem pr_idxKey {K : α → List Key} (hK : Primrec K) (hT : Primrec T) :
    Primrec fun a => @List.idxOf Key instBEqProd (T a) (K a) :=
  (list_idxOf.comp hT hK).of_eq fun _ => idxOf_key_eq _ _

/-- `listSlot` is primitive recursive in its arguments. -/
theorem pr_listSlot (hS : Primrec S) (hL : Primrec L) (hT : Primrec T) (hf : Primrec f) :
    Primrec fun a => listSlot (S a) (L a) (T a) (f a) :=
  nat_add.comp (nat_add.comp (pr_base hS) (nat_mul.comp (pr_idxKey (pr_keys hS hL) hT) (pr_wid hS hL))) hf

/-- `listSlots` is primitive recursive in its arguments. -/
theorem pr_listSlots (hS : Primrec S) (hL : Primrec L) (hT : Primrec T) :
    Primrec fun a => listSlots (S a) (L a) (T a) :=
  list_map (list_range.comp (pr_nOf hS hL hT)) (pr_listSlot (hS.comp fst) (hL.comp fst) (hT.comp fst) snd).to₂

/-- `List.replicate` is primitive recursive in its arguments. -/
theorem list_replicate_pr {β : Type} [Primcodable β] {n : α → ℕ} {b : α → β} (hn : Primrec n) (hb : Primrec b) :
    Primrec fun a => List.replicate (n a) (b a) :=
  (list_map (list_range.comp hn) (hb.comp fst).to₂).of_eq fun a => by simp [List.map_const']

/-- `listMats` is primitive recursive in its arguments. -/
theorem pr_listMats (hS : Primrec S) (hL : Primrec L) : Primrec fun a => listMats (S a) (L a) :=
  list_flatMap (pr_keys hS hL) (list_replicate_pr (pr_wid (hS.comp fst) (hL.comp fst))
    (Primrec.pair (pr_rowsK (hS.comp fst) (hL.comp fst) snd) (Primrec.pair (pr_colsK (hS.comp fst) (hL.comp fst) snd)
      (const none)))).to₂

/-- Mapping each entry `y` of `E a` to `(y.1, [(0, y.2.2, 0)])` is primitive recursive in `a`. -/
theorem pr_blkToks {E : α → List (ℕ × List ℕ × ℕ)} (hE : Primrec E) :
    Primrec fun a => (E a).map fun y => (y.1, ([(0, y.2.2, 0)] : List MTok)) :=
  list_map hE (Primrec.pair (fst.comp snd) (pr_cons (pr_tok (const 0) (snd.comp (snd.comp snd)) (const 0))
    pr_nil)).to₂

/-- `decToks` is primitive recursive in its arguments. -/
theorem pr_decToks (hS : Primrec S) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decToks (S a) (f a) (g a) := by
  have e1 := pr_blkToks (pr_eblk hS (const 0) (nat_sub.comp hg (const 1)))
  have e2 := pr_blkToks (pr_eblk hS (const 0) (nat_sub.comp hf (const 1)))
  have hS2 : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) => S z.1.1 := hS.comp (fst.comp fst)
  have hx : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) => z.1.2 := snd.comp fst
  have hy : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) => z.2 := snd
  have hg2 : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) => g z.1.1 := hg.comp (fst.comp fst)
  have row : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × (ℕ × List ℕ × ℕ) =>
      (z.2.1, ([(0, z.2.2.2, 0), (0, z.1.2.2.2, 0), (1, dimC (S z.1.1) (g z.1.1), 0), (3, 0, 0), (2, 0, 0)] :
        List MTok)) :=
    Primrec.pair (fst.comp hy) (pr_cons (pr_tok (const 0) (snd.comp (snd.comp hy)) (const 0))
      (pr_cons (pr_tok (const 0) (snd.comp (snd.comp hx)) (const 0))
        (pr_cons (pr_tok (const 1) (pr_dimC hS2 hg2) (const 0)) (pr_cons (const _) (pr_cons (const _) pr_nil)))))
  have e3 : Primrec fun a => (S a).eblk 0 (f a - 1) |>.flatMap fun x => ((S a).eblk x.1 (g a - 1)).map fun y =>
      (y.1, ([(0, y.2.2, 0), (0, x.2.2, 0), (1, dimC (S a) (g a), 0), (3, 0, 0), (2, 0, 0)] : List MTok)) :=
    list_flatMap (pr_eblk hS (const 0) (nat_sub.comp hf (const 1)))
      (list_map (pr_eblk (hS.comp fst) (fst.comp snd) (nat_sub.comp (hg.comp fst) (const 1))) row.to₂).to₂
  exact (Primrec.ite (c := fun a => f a = 0) (Primrec.eq.comp hf (const 0))
    (Primrec.ite (c := fun a => g a = 0) (Primrec.eq.comp hg (const 0)) (const [(0, [(1, 1, 0)])]) e1)
    (Primrec.ite (c := fun a => g a = 0) (Primrec.eq.comp hg (const 0)) e2 e3)).of_eq fun _ => rfl

/-- `odecToks` is primitive recursive in its arguments. -/
theorem pr_odecToks (hS : Primrec S) (hf : Primrec f) : Primrec fun a => odecToks (S a) (f a) :=
  pr_blkToks (pr_eblk hS (const 0) hf)

/-- `bin` is primitive recursive in its arguments. -/
theorem pr_bin {A B : α → List MTok} (hA : Primrec A) (hB : Primrec B) (hf : Primrec f) :
    Primrec fun a => bin (A a) (B a) (f a) :=
  list_append.comp (list_append.comp hA hB) (pr_cons (pr_tok hf (const 0) (const 0)) pr_nil)

/-- `slotTok` is primitive recursive in its arguments. -/
theorem pr_slotTok (hf : Primrec f) : Primrec fun a => slotTok (f a) := pr_cons (pr_tok (const 0) hf (const 0)) pr_nil

/-- `pslot` is primitive recursive in its arguments. -/
theorem pr_pslot {p : α → ℕ × List ℕ × ℕ} (hp : Primrec p) : Primrec fun a => pslot (p a) := snd.comp (snd.comp hp)

/-- `idsNode` is primitive recursive in its arguments. -/
theorem pr_idsNode (hS : Primrec S) (hL : Primrec L) : Primrec fun a => idsNode (S a) (L a) := by
  -- context (a, p, i) and (a, p, i, j)
  have c1 : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × ℕ =>
      (listSlots (S z.1.1) (L z.1.1) (1, 0, z.1.2.2.1, z.2, 0)).map fun v =>
        (bin (slotTok v) (slotTok (pslot z.1.2)) 2, ((0, z.1.2.1 - 1, [], z.2, 0) : Key)) := by
    have hS' : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × ℕ => S z.1.1 := hS.comp (fst.comp fst)
    have hL' : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × ℕ => L z.1.1 := hL.comp (fst.comp fst)
    have hp : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × ℕ => z.1.2 := snd.comp fst
    have hT : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × ℕ => ((1, 0, z.1.2.2.1, z.2, 0) : Key) :=
      Primrec.pair (const 1) (Primrec.pair (const 0) (Primrec.pair (fst.comp (snd.comp hp))
        (Primrec.pair snd (const 0))))
    exact list_map (pr_listSlots hS' hL' hT) (Primrec.pair (pr_bin (pr_slotTok snd)
      (pr_slotTok (pr_pslot (hp.comp fst))) (const 2)) (Primrec.pair (const 0) (Primrec.pair
        (nat_sub.comp (fst.comp (hp.comp fst)) (const 1)) (Primrec.pair (const []) (Primrec.pair
          (snd.comp fst) (const 0)))))).to₂
  have c2 : Primrec fun z : ((α × (ℕ × List ℕ × ℕ)) × ℕ) × ℕ =>
      (listSlots (S z.1.1.1) (L z.1.1.1) (3, 0, z.1.1.2.2.1, z.1.2, z.2)).map fun v =>
        (bin (slotTok v) (slotTok (pslot z.1.1.2)) 2, ((2, z.1.1.2.1 - 1, [], z.1.2, z.2) : Key)) := by
    have hS' : Primrec fun z : ((α × (ℕ × List ℕ × ℕ)) × ℕ) × ℕ => S z.1.1.1 := hS.comp (fst.comp (fst.comp fst))
    have hL' : Primrec fun z : ((α × (ℕ × List ℕ × ℕ)) × ℕ) × ℕ => L z.1.1.1 := hL.comp (fst.comp (fst.comp fst))
    have hp : Primrec fun z : ((α × (ℕ × List ℕ × ℕ)) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
    have hT : Primrec fun z : ((α × (ℕ × List ℕ × ℕ)) × ℕ) × ℕ => ((3, 0, z.1.1.2.2.1, z.1.2, z.2) : Key) :=
      Primrec.pair (const 3) (Primrec.pair (const 0) (Primrec.pair (fst.comp (snd.comp hp))
        (Primrec.pair (snd.comp fst) snd)))
    exact list_map (pr_listSlots hS' hL' hT) (Primrec.pair (pr_bin (pr_slotTok snd)
      (pr_slotTok (pr_pslot (hp.comp fst))) (const 2)) (Primrec.pair (const 2) (Primrec.pair
        (nat_sub.comp (fst.comp (hp.comp fst)) (const 1)) (Primrec.pair (const []) (Primrec.pair
          (snd.comp (fst.comp fst)) (snd.comp fst)))))).to₂
  have c3 : Primrec fun z : (α × (ℕ × List ℕ × ℕ)) × ℕ =>
      (listSlots (S z.1.1) (L z.1.1) (1, 0, z.1.2.2.1, z.2, 0)).map (fun v =>
        (bin (slotTok v) (slotTok (pslot z.1.2)) 2, ((0, z.1.2.1 - 1, [], z.2, 0) : Key))) ++
      (names (S z.1.1)).flatMap fun j => (listSlots (S z.1.1) (L z.1.1) (3, 0, z.1.2.2.1, z.2, j)).map fun v =>
        (bin (slotTok v) (slotTok (pslot z.1.2)) 2, ((2, z.1.2.1 - 1, [], z.2, j) : Key)) :=
    list_append.comp c1 (list_flatMap (pr_names (hS.comp (fst.comp fst))) c2.to₂)
  have c4 : Primrec fun z : α × (ℕ × List ℕ × ℕ) => if z.2.1 = 0 then [] else
      (names (S z.1)).flatMap fun i =>
      (listSlots (S z.1) (L z.1) (1, 0, z.2.2.1, i, 0)).map (fun v =>
        (bin (slotTok v) (slotTok (pslot z.2)) 2, ((0, z.2.1 - 1, [], i, 0) : Key))) ++
      (names (S z.1)).flatMap fun j => (listSlots (S z.1) (L z.1) (3, 0, z.2.2.1, i, j)).map fun v =>
        (bin (slotTok v) (slotTok (pslot z.2)) 2, ((2, z.2.1 - 1, [], i, j) : Key)) :=
    Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0)) (const []) (list_flatMap (pr_names (hS.comp fst)) c3.to₂)
  exact (list_flatMap (pr_pieces hL) c4.to₂).of_eq fun _ => rfl

/-- Flat-mapping `G` over the indexed rows of `R`, each row passed with its key and its token list,
    is primitive recursive in its arguments. -/
theorem pr_overRows' {σ : Type} [Primcodable σ] {R : α → List (ℕ × List MTok)} {G : α × ℕ × List MTok → List σ}
    (hR : Primrec R) (hG : Primrec G) :
    Primrec fun a => (List.range (R a).length).flatMap fun e =>
      G (a, ((R a).getD e (0, [])).1, ((R a).getD e (0, [])).2) := by
  have hr : Primrec fun z : α × ℕ => (R z.1).getD z.2 (0, []) := (list_getD (0, [])).comp (hR.comp fst) snd
  exact list_flatMap (list_range.comp (list_length.comp hR))
    (hG.comp (Primrec.pair fst (Primrec.pair (fst.comp hr) (snd.comp hr)))).to₂

/-- The argument of a loop body of `idsOld`: `(a, nb, B)`. -/
abbrev OArg (α : Type) := α × ℕ × List MTok

/-- `idsOld` is primitive recursive in its arguments. -/
theorem pr_idsOld (hS : Primrec S) (hL : Primrec L) (hf : Primrec f) (hl : Primrec l) :
    Primrec fun a => idsOld (S a) (L a) (f a) (l a) := by
  -- first part: context ((x, j), ne, Dt) then v
  have g1 : Primrec fun w : ((OArg α × ℕ) × ℕ × List MTok) =>
      (listSlots (S w.1.1.1) (L w.1.1.1) (1, 0, l w.1.1.1, w.1.2, 0)).map fun v =>
        (bin w.2.2 (bin w.1.1.2.2 (slotTok v) 3) 2, ((1, 0, (2 * f w.1.1.1 + 1) :: l w.1.1.1, w.2.1, 0) : Key)) := by
    have ha : Primrec fun w : ((OArg α × ℕ) × ℕ × List MTok) => w.1.1.1 := fst.comp (fst.comp fst)
    have hT : Primrec fun w : ((OArg α × ℕ) × ℕ × List MTok) => ((1, 0, l w.1.1.1, w.1.2, 0) : Key) :=
      Primrec.pair (const 1) (Primrec.pair (const 0) (Primrec.pair (hl.comp ha)
        (Primrec.pair (snd.comp fst) (const 0))))
    exact list_map (pr_listSlots (hS.comp ha) (hL.comp ha) hT)
      (Primrec.pair (pr_bin (snd.comp (snd.comp fst)) (pr_bin (snd.comp (snd.comp (fst.comp (fst.comp fst))))
        (pr_slotTok snd) (const 3)) (const 2))
        (Primrec.pair (const 1) (Primrec.pair (const 0) (Primrec.pair
          (list_cons.comp (succ.comp (nat_mul.comp (const 2) (hf.comp (ha.comp fst)))) (hl.comp (ha.comp fst)))
          (Primrec.pair (fst.comp (snd.comp fst)) (const 0)))))).to₂
  have g1' : Primrec fun y : OArg α × ℕ => (List.range (decToks (S y.1.1) y.1.2.1 y.2).length).flatMap fun e =>
      (fun w : ((OArg α × ℕ) × ℕ × List MTok) =>
        (listSlots (S w.1.1.1) (L w.1.1.1) (1, 0, l w.1.1.1, w.1.2, 0)).map fun v =>
          (bin w.2.2 (bin w.1.1.2.2 (slotTok v) 3) 2, ((1, 0, (2 * f w.1.1.1 + 1) :: l w.1.1.1, w.2.1, 0) : Key)))
        (y, ((decToks (S y.1.1) y.1.2.1 y.2).getD e (0, [])).1, ((decToks (S y.1.1) y.1.2.1 y.2).getD e (0, [])).2) :=
    pr_overRows' (pr_decToks (hS.comp (fst.comp fst)) (fst.comp (snd.comp fst)) snd) g1
  have g2 : Primrec fun w : (((OArg α × ℕ) × ℕ) × ℕ × List MTok) =>
      (listSlots (S w.1.1.1.1) (L w.1.1.1.1) (3, 0, l w.1.1.1.1, w.1.1.2, w.1.2)).map fun v =>
        (bin (bin w.2.2 [(1, (L w.1.1.1.1).P * dimC (S w.1.1.1.1) w.1.2, 0)] 3) (bin w.1.1.1.2.2 (slotTok v) 3) 2,
          ((3, 0, (2 * f w.1.1.1.1 + 1) :: l w.1.1.1.1, w.2.1, w.1.2) : Key)) := by
    have ha : Primrec fun w : (((OArg α × ℕ) × ℕ) × ℕ × List MTok) => w.1.1.1.1 :=
      fst.comp (fst.comp (fst.comp fst))
    have hj : Primrec fun w : (((OArg α × ℕ) × ℕ) × ℕ × List MTok) => w.1.2 := snd.comp fst
    have hT : Primrec fun w : (((OArg α × ℕ) × ℕ) × ℕ × List MTok) => ((3, 0, l w.1.1.1.1, w.1.1.2, w.1.2) : Key) :=
      Primrec.pair (const 3) (Primrec.pair (const 0) (Primrec.pair (hl.comp ha)
        (Primrec.pair (snd.comp (fst.comp fst)) hj)))
    exact list_map (pr_listSlots (hS.comp ha) (hL.comp ha) hT)
      (Primrec.pair (pr_bin (pr_bin (snd.comp (snd.comp fst))
          (pr_cons (pr_tok (const 1) (nat_mul.comp (pr_P (hL.comp (ha.comp fst))) (pr_dimC (hS.comp (ha.comp fst))
            (hj.comp fst))) (const 0)) pr_nil) (const 3))
        (pr_bin (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))) (pr_slotTok snd) (const 3)) (const 2))
        (Primrec.pair (const 3) (Primrec.pair (const 0) (Primrec.pair
          (list_cons.comp (succ.comp (nat_mul.comp (const 2) (hf.comp (ha.comp fst)))) (hl.comp (ha.comp fst)))
          (Primrec.pair (fst.comp (snd.comp fst)) (hj.comp fst)))))).to₂
  have g2' : Primrec fun y : (OArg α × ℕ) × ℕ =>
      (List.range (decToks (S y.1.1.1) y.1.1.2.1 y.1.2).length).flatMap fun e =>
      (fun w : (((OArg α × ℕ) × ℕ) × ℕ × List MTok) =>
        (listSlots (S w.1.1.1.1) (L w.1.1.1.1) (3, 0, l w.1.1.1.1, w.1.1.2, w.1.2)).map fun v =>
        (bin (bin w.2.2 [(1, (L w.1.1.1.1).P * dimC (S w.1.1.1.1) w.1.2, 0)] 3) (bin w.1.1.1.2.2 (slotTok v) 3) 2,
          ((3, 0, (2 * f w.1.1.1.1 + 1) :: l w.1.1.1.1, w.2.1, w.1.2) : Key)))
        (y, ((decToks (S y.1.1.1) y.1.1.2.1 y.1.2).getD e (0, [])).1,
          ((decToks (S y.1.1.1) y.1.1.2.1 y.1.2).getD e (0, [])).2) :=
    pr_overRows' (pr_decToks (hS.comp (fst.comp (fst.comp fst))) (fst.comp (snd.comp (fst.comp fst)))
      (snd.comp fst)) g2
  have body : Primrec fun x : OArg α =>
      ((names (S x.1)).flatMap fun j => (List.range (decToks (S x.1) x.2.1 j).length).flatMap fun e =>
        (listSlots (S x.1) (L x.1) (1, 0, l x.1, j, 0)).map fun v =>
          (bin ((decToks (S x.1) x.2.1 j).getD e (0, [])).2 (bin x.2.2 (slotTok v) 3) 2,
            ((1, 0, (2 * f x.1 + 1) :: l x.1, ((decToks (S x.1) x.2.1 j).getD e (0, [])).1, 0) : Key))) ++
      ((names (S x.1)).flatMap fun i => (names (S x.1)).flatMap fun j =>
        (List.range (decToks (S x.1) x.2.1 i).length).flatMap fun e =>
        (listSlots (S x.1) (L x.1) (3, 0, l x.1, i, j)).map fun v =>
          (bin (bin ((decToks (S x.1) x.2.1 i).getD e (0, [])).2 [(1, (L x.1).P * dimC (S x.1) j, 0)] 3)
            (bin x.2.2 (slotTok v) 3) 2,
            ((3, 0, (2 * f x.1 + 1) :: l x.1, ((decToks (S x.1) x.2.1 i).getD e (0, [])).1, j) : Key))) :=
    (list_append.comp (list_flatMap (pr_names (hS.comp fst)) g1'.to₂)
      (list_flatMap (pr_names (hS.comp fst)) (list_flatMap (pr_names (hS.comp (fst.comp fst))) g2'.to₂).to₂)).of_eq
      fun _ => rfl
  exact (pr_overRows' (pr_odecToks hS hf) body).of_eq fun _ => rfl

/-- The list of all pairs of slots of `T₁` and `T₂`, each pair encoded under `D` and paired with
    the key `K`, is primitive recursive in its arguments. -/
theorem pr_pairLoop {T₁ T₂ : α → Key} {D : α → List MTok} {K : α → Key} (hS : Primrec S) (hL : Primrec L)
    (h₁ : Primrec T₁) (h₂ : Primrec T₂) (hD : Primrec D) (hK : Primrec K) :
    Primrec fun a => (listSlots (S a) (L a) (T₁ a)).flatMap fun v => (listSlots (S a) (L a) (T₂ a)).map fun w =>
      (bin (D a) (bin (slotTok v) (slotTok w) 3) 2, K a) :=
  list_flatMap (pr_listSlots hS hL h₁) (list_map (pr_listSlots (hS.comp fst) (hL.comp fst) (h₂.comp fst))
    (Primrec.pair (pr_bin (hD.comp (fst.comp fst)) (pr_bin (pr_slotTok (snd.comp fst)) (pr_slotTok snd) (const 3))
      (const 2)) (hK.comp (fst.comp fst))).to₂).to₂

/-- The key `(a x, b x, u x, d x, e x)` is primitive recursive in `x` when its components are. -/
theorem pr_key {a b d e : α → ℕ} {u : α → List ℕ} (ha : Primrec a) (hb : Primrec b) (hu : Primrec u)
    (hd : Primrec d) (he : Primrec e) : Primrec fun x => ((a x, b x, u x, d x, e x) : Key) :=
  Primrec.pair ha (Primrec.pair hb (Primrec.pair hu (Primrec.pair hd he)))

/-- `idsChild` is primitive recursive in its arguments. -/
theorem pr_idsChild (hS : Primrec S) (hL : Primrec L) (hf : Primrec f) (hl : Primrec l) :
    Primrec fun a => idsChild (S a) (L a) (f a) (l a) := by
  have kc : ∀ {β : Type} [Primcodable β] {x : β → α}, Primrec x → Primrec fun b => 2 * f (x b) :: l (x b) :=
    fun hx => list_cons.comp (nat_mul.comp (const 2) (hf.comp hx)) (hl.comp hx)
  -- part 1: context ((a, i), j) then rows
  have p1 := list_flatMap (pr_names hS) (list_flatMap (pr_names (hS.comp fst))
    (pr_overRows' (pr_decToks (hS.comp (fst.comp fst)) (snd.comp fst) snd)
      (pr_pairLoop (hS.comp (fst.comp (fst.comp fst))) (hL.comp (fst.comp (fst.comp fst)))
        (pr_key (const 0) (hf.comp (fst.comp (fst.comp fst))) (const []) (snd.comp (fst.comp fst)) (const 0))
        (pr_key (const 1) (const 0) (hl.comp (fst.comp (fst.comp fst))) (snd.comp fst) (const 0))
        (snd.comp snd)
        (pr_key (const 1) (const 0) (kc (fst.comp (fst.comp fst))) (fst.comp snd) (const 0)))).to₂).to₂
  -- part 2: context (((a, i), i'), j) then rows
  have a2 : Primrec fun z : (((α × ℕ) × ℕ) × ℕ) => z.1.1.1 := fst.comp (fst.comp fst)
  have p2 := list_flatMap (pr_names hS) (list_flatMap (pr_names (hS.comp fst)) (list_flatMap
    (pr_names (hS.comp (fst.comp fst)))
    (pr_overRows' (pr_decToks (hS.comp a2) (snd.comp (fst.comp fst)) (snd.comp fst))
      (pr_pairLoop (hS.comp (a2.comp fst)) (hL.comp (a2.comp fst))
        (pr_key (const 0) (hf.comp (a2.comp fst)) (const []) (snd.comp (fst.comp (fst.comp fst))) (const 0))
        (pr_key (const 3) (const 0) (hl.comp (a2.comp fst)) (snd.comp (fst.comp fst)) (snd.comp fst))
        (pr_bin (snd.comp snd) (pr_cons (pr_tok (const 1) (nat_mul.comp (pr_P (hL.comp (a2.comp fst)))
          (pr_dimC (hS.comp (a2.comp fst)) (snd.comp fst))) (const 0)) pr_nil) (const 3))
        (pr_key (const 3) (const 0) (kc (a2.comp fst)) (fst.comp snd) (snd.comp fst)))).to₂).to₂).to₂
  -- part 3: context (((a, i), j), j') then rows
  have p3 := list_flatMap (pr_names hS) (list_flatMap (pr_names (hS.comp fst)) (list_flatMap
    (pr_names (hS.comp (fst.comp fst)))
    (pr_overRows' (pr_decToks (hS.comp a2) (snd.comp fst) snd)
      (pr_pairLoop (hS.comp (a2.comp fst)) (hL.comp (a2.comp fst))
        (pr_key (const 2) (hf.comp (a2.comp fst)) (const []) (snd.comp (fst.comp (fst.comp fst)))
          (snd.comp (fst.comp fst)))
        (pr_key (const 1) (const 0) (hl.comp (a2.comp fst)) (snd.comp fst) (const 0))
        (pr_bin (pr_cons (pr_tok (const 1) (nat_mul.comp (pr_dimC (hS.comp (a2.comp fst))
          (snd.comp (fst.comp (fst.comp fst)))) (pr_P (hL.comp (a2.comp fst)))) (const 0)) pr_nil) (snd.comp snd)
          (const 3))
        (pr_key (const 3) (const 0) (kc (a2.comp fst)) (snd.comp (fst.comp (fst.comp fst))) (fst.comp snd)))).to₂).to₂).to₂
  -- part 4
  have p4 := Primrec.ite (c := fun a => f a = (L a).mk) (Primrec.eq.comp hf (pr_mk hL))
    (list_flatMap (pr_names hS) (list_map (pr_listSlots (hS.comp fst) (hL.comp fst)
        (pr_key (const 1) (const 0) (hl.comp fst) snd (const 0)))
      (Primrec.pair (pr_bin (pr_cons (pr_tok (const 1) (pr_P (hL.comp (fst.comp fst))) (const 0)) pr_nil)
        (pr_slotTok snd) (const 3))
        (pr_key (const 3) (const 0) (kc (fst.comp fst)) (const 0) (snd.comp fst))).to₂).to₂)
    (const ([] : List (List MTok × Key)))
  exact (list_append.comp (list_append.comp (list_append.comp p1 p2) p3) p4).of_eq fun _ => rfl

/-- `idsFill` is primitive recursive in its arguments. -/
theorem pr_idsFill (hS : Primrec S) (hL : Primrec L) (hl : Primrec l) :
    Primrec fun a => idsFill (S a) (L a) (l a) := by
  have hc : Primrec₂ fun (a : α) (p : ℕ × List ℕ) =>
      if p.1 % 2 = 0 then idsChild (S a) (L a) (p.1 / 2) p.2 else idsOld (S a) (L a) (p.1 / 2) p.2 :=
    (Primrec.ite (c := fun z : α × (ℕ × List ℕ) => z.2.1 % 2 = 0)
      (Primrec.eq.comp (nat_mod.comp (fst.comp snd) (const 2)) (const 0))
      (pr_idsChild (hS.comp fst) (hL.comp fst) (nat_div.comp (fst.comp snd) (const 2)) (snd.comp snd))
      (pr_idsOld (hS.comp fst) (hL.comp fst) (nat_div.comp (fst.comp snd) (const 2)) (snd.comp snd))).to₂
  refine (list_casesOn hl (const ([] : List (List MTok × Key))) hc).of_eq fun a => ?_
  cases l a <;> rfl

/-- `preIds` is primitive recursive in its arguments. -/
theorem pr_preIds (hS : Primrec S) (hL : Primrec L) : Primrec fun a => preIds (S a) (L a) :=
  list_append.comp (list_append.comp (const idsUnit) (pr_idsNode hS hL))
    (list_flatMap (pr_fills hL) (pr_idsFill (hS.comp fst) (hL.comp fst) snd).to₂)

/-- Filtering is the flat map of singletons or empty lists. -/
theorem filter_eq_flatMap' {β : Type} (p : β → Bool) (l : List β) :
    l.filter p = l.flatMap fun x => if p x then [x] else [] := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih]

/-- `posIds` is primitive recursive in its arguments. -/
theorem pr_posIds (hS : Primrec S) (hL : Primrec L) : Primrec fun a => posIds (S a) (L a) :=
  (list_flatMap (pr_preIds hS hL) (Primrec.ite (c := fun z : α × (List MTok × Key) =>
      0 < nOf (S z.1) (L z.1) z.2.2)
    (nat_lt.comp (const 0) (pr_nOf (hS.comp fst) (hL.comp fst) (snd.comp snd)))
    (pr_cons snd pr_nil) (const [])).to₂).of_eq fun a => by
      rw [posIds, filter_eq_flatMap']; simp

/-- `base2` is primitive recursive in its arguments. -/
theorem pr_base2 (hS : Primrec S) (hL : Primrec L) : Primrec fun a => base2 (S a) (L a) :=
  nat_add.comp (pr_base hS) (nat_mul.comp (list_length.comp (pr_keys hS hL)) (pr_wid hS hL))

/-- `coefSlot` is primitive recursive in its arguments. -/
theorem pr_coefSlot (hS : Primrec S) (hL : Primrec L) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => coefSlot (S a) (L a) (f a) (g a) :=
  nat_add.comp (nat_add.comp (pr_base2 hS hL) (nat_mul.comp hf (pr_wid hS hL))) hg

/-- The right fold building a sum of programs gives the sum program and whether the list is empty. -/
theorem sumToks_foldr (ts : List (List MTok)) :
    ts.foldr (fun t (acc : Bool × List MTok) => (false, bif acc.1 then t else bin t acc.2 5)) (true, []) =
      (ts.isEmpty, sumToks ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldr_cons, ih]
    cases ts with
    | nil => rfl
    | cons u us => rfl

/-- The function `sumToks` is primitive recursive. -/
theorem sumToks_pr : Primrec sumToks := by
  have h := list_foldr (f := fun ts : List (List MTok) => ts) (g := fun _ => ((true, []) : Bool × List MTok))
    (h := fun _ (p : List MTok × (Bool × List MTok)) => (false, bif p.2.1 then p.1 else bin p.1 p.2.2 5))
    Primrec.id (const _) (Primrec.pair (const false) (Primrec.cond (fst.comp (snd.comp snd)) (fst.comp snd)
      (pr_bin (fst.comp snd) (snd.comp (snd.comp snd)) (const 5)))).to₂
  refine (snd.comp h).of_eq fun ts => ?_
  show (ts.foldr (fun t (acc : Bool × List MTok) => (false, bif acc.1 then t else bin t acc.2 5)) (true, [])).2 = _
  rw [sumToks_foldr]

/-- `spanToks` is primitive recursive in its arguments. -/
theorem pr_spanToks (hS : Primrec S) (hL : Primrec L) (hf : Primrec f) (hT : Primrec T) :
    Primrec fun a => spanToks (S a) (L a) (f a) (T a) :=
  sumToks_pr.comp (list_map (list_range.comp (pr_nOf hS hL hT))
    (pr_bin (pr_slotTok (pr_coefSlot (hS.comp fst) (hL.comp fst) (hf.comp fst) snd))
      (pr_slotTok (pr_listSlot (hS.comp fst) (hL.comp fst) (hT.comp fst) snd)) (const 3)).to₂)

/-- `zipIdx` pairs each entry with its index. -/
theorem zipIdx_eq_map_range {β : Type} (d : β) (l : List β) :
    l.zipIdx = (List.range l.length).map fun i => (l.getD i d, i) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_zipIdx] at h1
    simp [List.getElem_zipIdx, List.getElem?_eq_getElem h1]

/-- `closureIds` is primitive recursive in its arguments. -/
theorem pr_closureIds (hS : Primrec S) (hL : Primrec L) : Primrec fun a => closureIds (S a) (L a) := by
  have hg : Primrec fun z : α × ℕ => (posIds (S z.1) (L z.1)).getD z.2 ([], (0, 0, [], 0, 0)) :=
    (list_getD _).comp (pr_posIds (hS.comp fst) (hL.comp fst)) snd
  refine (list_map (list_range.comp (list_length.comp (pr_posIds hS hL)))
    (Primrec.pair (fst.comp hg) (pr_spanToks (hS.comp fst) (hL.comp fst) snd (snd.comp hg))).to₂).of_eq fun a => ?_
  unfold closureIds
  rw [zipIdx_eq_map_range ([], (0, 0, [], 0, 0)), List.map_map]
  rfl

/-- `coefMats` is primitive recursive in its arguments. -/
theorem pr_coefMats (hS : Primrec S) (hL : Primrec L) : Primrec fun a => coefMats (S a) (L a) :=
  list_replicate_pr (nat_mul.comp (list_length.comp (pr_posIds hS hL)) (pr_wid hS hL)) (const _)

/-- The sum of a list is primitive recursive. -/
theorem list_sum_pr : Primrec fun l : List ℕ => l.sum :=
  (list_foldr Primrec.id (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => by
    rw [List.sum_eq_foldr]; rfl

/-- `headIdx` is primitive recursive as a function of the tuple of its arguments. -/
theorem headIdx_pr : Primrec fun x : ℕ × ℕ × ℕ => headIdx x.1 x.2.1 x.2.2 :=
  list_sum_pr.comp (list_map (list_range.comp (const 4))
    (nat_mul.comp (Primrec.ite (c := fun z : (ℕ × ℕ × ℕ) × ℕ => z.2 < 3)
      (nat_lt.comp snd (const 3)) (fst.comp (snd.comp fst))
      (snd.comp (snd.comp fst))) (natPow_pr.comp (fst.comp fst) snd)).to₂)

/-- `tailIdx` is primitive recursive as a function of the tuple of its arguments. -/
theorem tailIdx_pr : Primrec fun x : ℕ × ℕ × ℕ => tailIdx x.1 x.2.1 x.2.2 :=
  headIdx_pr.comp (Primrec.pair fst (Primrec.pair (snd.comp snd) (fst.comp snd)))

/-- `headIdx` is primitive recursive in its arguments. -/
theorem pr_headIdx {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => headIdx (a x) (b x) (c x) :=
  headIdx_pr.comp (Primrec.pair ha (Primrec.pair hb hc))

/-- `tailIdx` is primitive recursive in its arguments. -/
theorem pr_tailIdx {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => tailIdx (a x) (b x) (c x) :=
  tailIdx_pr.comp (Primrec.pair ha (Primrec.pair hb hc))

/-- `base3` is primitive recursive in its arguments. -/
theorem pr_base3 (hS : Primrec S) (hL : Primrec L) : Primrec fun a => base3 (S a) (L a) :=
  nat_add.comp (pr_base2 hS hL) (nat_mul.comp (list_length.comp (pr_posIds hS hL)) (pr_wid hS hL))

/-- `unitP` is primitive recursive in its arguments. -/
theorem pr_unitP (hS : Primrec S) (hL : Primrec L) (hf : Primrec f) : Primrec fun a => unitP (S a) (L a) (f a) :=
  nat_add.comp (pr_base3 hS hL) hf

/-- `unitPP` is primitive recursive in its arguments. -/
theorem pr_unitPP (hS : Primrec S) (hL : Primrec L) (hf : Primrec f) : Primrec fun a => unitPP (S a) (L a) (f a) :=
  nat_add.comp (nat_add.comp (pr_base3 hS hL) (pr_P hL)) hf

/-- The function `unitLit` is primitive recursive. -/
theorem unitLit_pr : Primrec₂ unitLit :=
  list_map (list_range.comp fst) (pr_cons (Primrec.ite (c := fun z : (ℕ × ℕ) × ℕ => z.2 = z.1.2)
    (Primrec.eq.comp snd (snd.comp fst)) (const ((CP.int 1, CP.int 1) : NumC))
    (const ((CP.int 0, CP.int 1) : NumC))) pr_nil).to₂

/-- `unitMats` is primitive recursive in its arguments. -/
theorem pr_unitMats (hL : Primrec L) : Primrec fun a => unitMats (L a) :=
  list_append.comp (list_map (list_range.comp (pr_P hL))
      (Primrec.pair (pr_P (hL.comp fst)) (Primrec.pair (const 1) (option_some.comp
        (unitLit_pr.comp (pr_P (hL.comp fst)) snd)))).to₂)
    (list_map (list_range.comp (nat_mul.comp (pr_P hL) (pr_P hL)))
      (Primrec.pair (nat_mul.comp (pr_P (hL.comp fst)) (pr_P (hL.comp fst))) (Primrec.pair (const 1)
        (option_some.comp (unitLit_pr.comp (nat_mul.comp (pr_P (hL.comp fst)) (pr_P (hL.comp fst))) snd)))).to₂)

/-- The function `quads` is primitive recursive. -/
theorem quads_pr : Primrec quads := by
  have hr : ∀ {β : Type} [Primcodable β] {x : β → EvenLayout}, Primrec x → Primrec fun b => List.range (x b).q :=
    fun hx => list_range.comp (pr_q hx)
  exact list_flatMap (hr Primrec.id) (list_flatMap (hr fst) (list_flatMap (hr (fst.comp fst))
    (list_map (hr (fst.comp (fst.comp fst))) (Primrec.pair (snd.comp (fst.comp (fst.comp fst)))
      (Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (snd.comp fst) snd))).to₂).to₂).to₂).to₂

/-- `entryToks` is primitive recursive in its arguments. -/
theorem pr_entryToks {a b c : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => entryToks (a x) (b x) (c x) :=
  pr_cons (pr_tok (const 0) ha (const 0)) (pr_cons (const _) (pr_cons (pr_tok (const 0) hb (const 0))
    (pr_cons (const _) (pr_cons (pr_tok (const 0) hc (const 0)) (pr_cons (const _) pr_nil)))))

/-- Mapping each quadruple of `quads` to its pair of head and tail unit-slot codes, prefixed by the
    slot code of `X` and `Y` under `D`, is primitive recursive in its arguments. -/
theorem pr_quadPair {D : α → List MTok} {X Y : α → ℕ} (hS : Primrec S) (hL : Primrec L) (hD : Primrec D)
    (hX : Primrec X) (hY : Primrec Y) :
    Primrec fun a => (quads (L a)).map fun x =>
      (bin (bin (D a) (bin (slotTok (X a)) (slotTok (Y a)) 3) 2)
          (slotTok (unitPP (S a) (L a) (headIdx (L a).q x.1 x.2.2.1 * (L a).P +
            headIdx (L a).q x.2.1 x.2.2.2))) 2,
       bin (bin (D a) (bin (slotTok (X a)) (slotTok (Y a)) 3) 2)
          (slotTok (unitPP (S a) (L a) (tailIdx (L a).q x.1 x.2.2.1 * (L a).P +
            tailIdx (L a).q x.2.1 x.2.2.2))) 2) := by
  have hA : Primrec fun z : α × (ℕ × ℕ × ℕ × ℕ) => bin (D z.1) (bin (slotTok (X z.1)) (slotTok (Y z.1)) 3) 2 :=
    pr_bin (hD.comp fst) (pr_bin (pr_slotTok (hX.comp fst)) (pr_slotTok (hY.comp fst)) (const 3)) (const 2)
  have hl : Primrec fun z : α × (ℕ × ℕ × ℕ × ℕ) => L z.1 := hL.comp fst
  have x1 : Primrec fun z : α × (ℕ × ℕ × ℕ × ℕ) => z.2.1 := fst.comp snd
  have x2 : Primrec fun z : α × (ℕ × ℕ × ℕ × ℕ) => z.2.2.1 := fst.comp (snd.comp snd)
  have x3 : Primrec fun z : α × (ℕ × ℕ × ℕ × ℕ) => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have x4 : Primrec fun z : α × (ℕ × ℕ × ℕ × ℕ) => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact list_map (quads_pr.comp hL) (Primrec.pair
    (pr_bin hA (pr_slotTok (pr_unitPP (hS.comp fst) hl (nat_add.comp (nat_mul.comp
      (pr_headIdx (pr_q hl) x1 x3) (pr_P hl)) (pr_headIdx (pr_q hl) x2 x4)))) (const 2))
    (pr_bin hA (pr_slotTok (pr_unitPP (hS.comp fst) hl (nat_add.comp (nat_mul.comp
      (pr_tailIdx (pr_q hl) x1 x3) (pr_P hl)) (pr_tailIdx (pr_q hl) x2 x4)))) (const 2))).to₂

/-- `testIds` is primitive recursive in its arguments. -/
theorem pr_testIds (hS : Primrec S) (hL : Primrec L) : Primrec fun a => testIds (S a) (L a) := by
  -- first part
  have hl : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ × ℕ) => L z.1.1 := hL.comp (fst.comp fst)
  have hs : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ × ℕ) => S z.1.1 := hS.comp (fst.comp fst)
  have hSl : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ × ℕ) => z.1.2 := snd.comp fst
  have x1 : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ × ℕ) => z.2.1 := fst.comp snd
  have x2 : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ × ℕ) => z.2.2.1 := fst.comp (snd.comp snd)
  have x3 : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ × ℕ) => z.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have x4 : Primrec fun z : (α × ℕ) × (ℕ × ℕ × ℕ × ℕ) => z.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have q1 := list_flatMap (pr_listSlots hS hL (pr_key (const 2) (pr_mk hL) (const []) (const 0) (const 0)))
    (list_map (quads_pr.comp (hL.comp fst)) (Primrec.pair
      (pr_entryToks (pr_unitP hs hl (pr_headIdx (pr_q hl) x2 x4)) hSl
        (pr_unitP hs hl (pr_headIdx (pr_q hl) x1 x3)))
      (pr_entryToks (pr_unitP hs hl (pr_tailIdx (pr_q hl) x2 x4)) hSl
        (pr_unitP hs hl (pr_tailIdx (pr_q hl) x1 x3)))).to₂).to₂
  -- second part: w = (((a, i), j), ne, Dt)
  have wa : Primrec fun w : ((α × ℕ) × ℕ) × ℕ × List MTok => w.1.1.1 := fst.comp (fst.comp fst)
  have wi : Primrec fun w : ((α × ℕ) × ℕ) × ℕ × List MTok => w.1.1.2 := snd.comp (fst.comp fst)
  have wj : Primrec fun w : ((α × ℕ) × ℕ) × ℕ × List MTok => w.1.2 := snd.comp fst
  have G := Primrec.ite (c := fun w : ((α × ℕ) × ℕ) × ℕ × List MTok => w.2.1 = 0)
    (Primrec.eq.comp (fst.comp snd) (const 0))
    (list_flatMap (pr_listSlots (hS.comp wa) (hL.comp wa) (pr_key (const 0) (pr_mk (hL.comp wa)) (const [])
        wi (const 0)))
      (list_flatMap (pr_listSlots (hS.comp (wa.comp fst)) (hL.comp (wa.comp fst)) (pr_key (const 0)
          (pr_mk (hL.comp (wa.comp fst))) (const []) (wj.comp fst) (const 0)))
        (pr_quadPair (hS.comp (wa.comp (fst.comp fst))) (hL.comp (wa.comp (fst.comp fst)))
          (snd.comp (snd.comp (fst.comp fst))) (snd.comp fst) snd).to₂).to₂)
    (const ([] : List (List MTok × List MTok)))
  have q2 := list_flatMap (pr_names hS) (list_flatMap (pr_names (hS.comp fst))
    (pr_overRows' (pr_decToks (hS.comp (fst.comp fst)) (snd.comp fst) snd) G).to₂).to₂
  exact (list_append.comp q1 q2).of_eq fun _ => rfl

end Gen

/-- **The augmented shape is primitive recursive** in the shape and the layout. -/
theorem evenAug_primrec : Primrec fun x : Shape × EvenLayout => evenAug x.1 x.2 := by
  have hm : Primrec fun x : Shape × EvenLayout =>
      x.1.mats ++ listMats x.1 x.2 ++ coefMats x.1 x.2 ++ unitMats x.2 :=
    list_append.comp (list_append.comp (list_append.comp (pr_mats fst) (pr_listMats fst snd))
      (pr_coefMats fst snd)) (pr_unitMats snd)
  have he : Primrec fun x : Shape × EvenLayout => x.1.extra ++ closureIds x.1 x.2 ++ testIds x.1 x.2 :=
    list_append.comp (list_append.comp (pr_extra fst) (pr_closureIds fst snd)) (pr_testIds fst snd)
  exact Primrec.comp (f := fun y : Shape × List (ℕ × ℕ × Option (List (List NumC))) × Ids => withME y.1 y.2.1 y.2.2)
    (g := fun x : Shape × EvenLayout => (x.1, x.1.mats ++ listMats x.1 x.2 ++ coefMats x.1 x.2 ++ unitMats x.2,
      x.1.extra ++ closureIds x.1 x.2 ++ testIds x.1 x.2)) Shape.withME_primrec (Primrec.pair fst (Primrec.pair hm he))

/-- **The augmented sentence of the header layout is computable** (the hypothesis `haug` of
`evenSpecA`). -/
theorem evenAug_layOf_computable : Computable fun s : Shape => evenAug s (layOf s) :=
  Computable.comp (f := fun x : Shape × EvenLayout => evenAug x.1 x.2) (g := fun s => (s, layOf s))
    evenAug_primrec.to_comp (Computable.pair Computable.id layOf_computable)

end SymPlGH.Decision.Even.Cert
