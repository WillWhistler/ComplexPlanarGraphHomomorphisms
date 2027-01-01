module

public import SymPlGH.Decision.Compile.Bal.OddPal.Carrier

/-!
# The certificate data of a passing certificate of the odd branch in column form

See Section 44. The further identities of the odd
branch (`oddMore`): for each carrier the size of its encoding slot (the size of its word by the colours of the
replica), the decoded unitor identities at the reference, the size of `η̂`, and for every sort the size of its
encoding slot after the palette (`V^k` by the colours of the replica) and the isometry identity `ι^* ι = 1` there
(`iotaIds`, `isoId`; Section 43: each letter is represented by an isometry `ι`, with `ι^*ι = 1` on each internal
strand).
With the map tests of the listed generators, the checks of a layout in column form (`colsCore`, with the pull back
`oddPull` of the tested word), its size identities (`blkSz`, contained in the block checks of the layout in row
form) and the check that the layout lists the carriers (`oddSortsOK`), they give the identities of a passing
certificate in column form (`odd_col_cert`, the structure `ColCert` of `ColsCert`) with the carriers `V`, `V^∨` as the
literal letters, and the sizes and the isometries of the encoding slots of the sorts (`odd_hsz`, `odd_hio`). The
further identities are a program of the embedded language (`oddMore_computable`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile
open SymPlGH.Decision.RealTest (envOf)
open SymPlGH.Decision.Compile.Bal.RowsCert SymPlGH.Decision.Compile.Bal.RowsEnc SymPlGH.Decision.Compile.Bal.RowsRd
open SymPlGH.Decision.Compile.Bal.Cols

/-! ### The further identities -/

/-- **The isometry identity** of the slot `k` with `n` columns: `k^* k = 1_n`. -/
def isoId (k n : ℕ) : List MTok × List MTok := ([(0, k, 0), (4, 0, 0), (0, k, 0), (2, 0, 0)], [(1, n, 0)])

/-- **The identities of the encoding slots of the sorts** (Section 43: each letter is represented by
an isometry `ι` into a
word on an alphabet of carriers): the slot `b + i` of the sort of index `i` has the size `q^k × q` of an encoding in
`V^k` (`k = sortKi h i`, `q` the colours of the replica) and is an isometry. -/
def iotaIds (b h q : ℕ) : Ids :=
  (List.range (2 * h)).map (fun i => sizeId (b + i) (q ^ sortKi h i) q) ++
    (List.range (2 * h)).map (fun i => isoId (b + i) q)

/-- **The further identities of the odd branch** at a layout: for each carrier the size of its encoding slot, the
decoded unitor identities at the reference, the size of `η̂`, and the identities of the encoding slots of the sorts
after the palette. -/
def oddMore (cc : CycCode) (s : Shape) (lay : ColsLayout) : Ids :=
  (List.range 2).map (fun i =>
      sizeId (sortJ lay.1.2.2.2.2 i) (s.csz (sortW lay.1.2.2.2.2 i)) (cc.2.2.1 ^ repDeg cc)) ++
    [luId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1, ruId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1,
      sizeId lay.1.1 s.kdim 1] ++
    iotaIds (oddGensC cc).length (2 ^ (cc.1 + 1)) (cc.2.2.1 ^ repDeg cc)

/-- The function `isoId` is primitive recursive. -/
theorem isoId_primrec : Primrec₂ isoId := by
  have hk : Primrec fun x : ℕ × ℕ => ((0, x.1, 0) : MTok) := pr_tok (Primrec.const 0) Primrec.fst (Primrec.const 0)
  have hn : Primrec fun x : ℕ × ℕ => ((1, x.2, 0) : MTok) := pr_tok (Primrec.const 1) Primrec.snd (Primrec.const 0)
  have h1 : Primrec fun x : ℕ × ℕ => [((0, x.1, 0) : MTok), (4, 0, 0), (0, x.1, 0), (2, 0, 0)] :=
    pr_cons hk (pr_cons (Primrec.const _) (pr_cons hk (Primrec.const _)))
  exact (Primrec.pair h1 (pr_cons hn pr_nil)).of_eq fun _ => rfl

/-- `iotaIds` is primitive recursive as a function of the tuple of its arguments. -/
theorem iotaIds_primrec : Primrec fun x : ℕ × ℕ × ℕ => iotaIds x.1 x.2.1 x.2.2 := by
  have p1 : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have p3 : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have pi : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.2 := Primrec.snd
  have hb : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.1 + p.2 := Primrec.nat_add.comp p1 pi
  have hk : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => p.1.2.2 ^ sortKi p.1.2.1 p.2 :=
    Primrec.nat_pow.comp p3 (sortKi_primrec.comp p2 pi)
  have hs : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => sizeId (p.1.1 + p.2) (p.1.2.2 ^ sortKi p.1.2.1 p.2) p.1.2.2 :=
    sizeId_primrec.comp (Primrec.pair hb (Primrec.pair hk p3))
  have hi : Primrec fun p : (ℕ × ℕ × ℕ) × ℕ => isoId (p.1.1 + p.2) p.1.2.2 := isoId_primrec.comp hb p3
  have hr : Primrec fun x : ℕ × ℕ × ℕ => List.range (2 * x.2.1) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
  exact (Primrec.list_append.comp (Primrec.list_map hr hs.to₂) (Primrec.list_map hr hi.to₂)).of_eq fun _ => rfl

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog SymPlGH.Decision.Run.Spec.Prog
open SymPlGH.Decision.Compile.Bal.Prog (mtokT shapeT)

variable {Γ : List Ty}

/-- `luId` is computable as a function of the tuple of its arguments. -/
theorem luIdS_computable : Computable fun x : Shape × List ℕ × ℕ × ℕ × ℕ =>
    luId x.1.view x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (OrdPal.luId_primrec.comp (Primrec.pair (view_primrec.comp Primrec.fst) Primrec.snd)).to_comp

/-- `ruId` is computable as a function of the tuple of its arguments. -/
theorem ruIdS_computable : Computable fun x : Shape × List ℕ × ℕ × ℕ × ℕ =>
    ruId x.1.view x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (OrdPal.ruId_primrec.comp (Primrec.pair (view_primrec.comp Primrec.fst) Primrec.snd)).to_comp

/-- The decoded left unitor identity on `(s, bas, η̂, c, j)`. -/
def luIdE (s : Expr Γ shapeT) (bas : Expr Γ (.list .nat)) (eta c j : Expr Γ .nat) :
    Expr Γ (.prod (.list mtokT) (.list mtokT)) :=
  fn (σ := .prod shapeT (.prod (.list .nat) (.prod .nat (.prod .nat .nat)))) _ luIdS_computable
    (.pair s (.pair bas (.pair eta (.pair c j))))

/-- The decoded right unitor identity on `(s, bas, η̂, c, j)`. -/
def ruIdE (s : Expr Γ shapeT) (bas : Expr Γ (.list .nat)) (eta c j : Expr Γ .nat) :
    Expr Γ (.prod (.list mtokT) (.list mtokT)) :=
  fn (σ := .prod shapeT (.prod (.list .nat) (.prod .nat (.prod .nat .nat)))) _ ruIdS_computable
    (.pair s (.pair bas (.pair eta (.pair c j))))

/-- The size identity of a slot. -/
def sizeIdE (k r c : Expr Γ .nat) : Expr Γ (.prod (.list mtokT) (.list mtokT)) :=
  fn (σ := .prod .nat (.prod .nat .nat)) _ sizeId_primrec.to_comp (.pair k (.pair r c))

/-- The size of the word of a list of letter codes. -/
def wordSzE (s : Expr Γ shapeT) (l : Expr Γ (.list .nat)) : Expr Γ .nat :=
  fn (σ := .prod shapeT (.list .nat)) (τ := .nat) (fun x : Shape × List ℕ => x.1.csz x.2) csz_primrec.to_comp
    (.pair s l)

/-- The dimension of the reference. -/
def refDimE (s : Expr Γ shapeT) : Expr Γ .nat := fn (σ := shapeT) (τ := .nat) Shape.kdim Shape.kdim_primrec.to_comp s

/-- The size identity of the encoding slot of the carrier of index `i`. -/
def sortSizeE (cc : Expr Γ cycT) (s : Expr Γ shapeT) (lay : Expr Γ colsLayT) (i : Expr Γ .nat) :
    Expr Γ (.prod (.list mtokT) (.list mtokT)) :=
  sizeIdE (snd (getD (encLE lay) i ([], 0))) (wordSzE s (fst (getD (encLE lay) i ([], 0))))
    (colsE cc)

/-- The identities of the encoding slots of the sorts. -/
def iotaIdsE (cc : Expr Γ cycT) : Expr Γ (.list (.prod (.list mtokT) (.list mtokT))) :=
  .prim (σ := .prod .nat (.prod .nat .nat)) (τ := .list (.prod (.list mtokT) (.list mtokT)))
    (fun x => iotaIds x.1 x.2.1 x.2.2) iotaIds_primrec (.pair (length (gensE cc)) (.pair (periodE cc) (colsE cc)))

/-- **The further identities of the odd branch as a program** on `(cc, s, lay)`. -/
def oddMoreP : Expr [.prod cycT (.prod shapeT colsLayT)] (.list (.prod (.list mtokT) (.list mtokT))) :=
  append (append (map (range (.const 2))
      (sortSizeE (fst v1) (fst (snd v1)) (snd (snd v1)) v0))
    (cons (luIdE (fst (snd v0)) (fst (snd (snd (snd (fst (snd (snd v0))))))) (fst (fst (snd (snd v0))))
        (.const 0) (fst (fst (snd (snd v0)))))
      (cons (ruIdE (fst (snd v0)) (fst (snd (snd (snd (fst (snd (snd v0))))))) (fst (fst (snd (snd v0))))
          (.const 0) (fst (fst (snd (snd v0)))))
        (cons (sizeIdE (fst (fst (snd (snd v0)))) (refDimE (fst (snd v0))) (.const 1)) nil))))
    (iotaIdsE (fst v0))

/-- **The further identities of the odd branch are computable.** -/
theorem oddMore_computable : Computable fun x : CycCode × Shape × ColsLayout => oddMore x.1 x.2.1 x.2.2 :=
  (computable_closed oddMoreP rfl).of_eq fun x => by
    simp [oddMoreP, oddMore, sortSizeE, luIdE, ruIdE, sizeIdE, wordSzE, refDimE, encLE, sortW, sortJ, repDeg,
      iotaIdsE, eval_primE]

end Prog

/-! ### The certificate data -/

section Cert

set_option quotPrecheck false

variable (cc : CycCode) [NeZero cc.2.2.1]
variable {s : Shape} {A : ℕ → FM} {M : Model s A} {lay : ColsLayout} {P : Pal}

local notation "q" => Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1)

/-- Every carrier index is below two. -/
theorem carIota_lt : ∀ x : Bool ⊕ Empty, carIota x < 2
  | .inl b => by cases b <;> simp [carIota]
  | .inr e => e.elim

/-- **The isometry identity of a slot holds**: its columns and `k^* k = 1`. -/
theorem isoId_iso (hEx : s.Extra A) {k n : ℕ} (h : isoId k n ∈ s.extra) :
    s.cols k = n ∧ fmul n (s.rows k) n (fadj (s.rows k) n (s.mat A k)) (s.mat A k) = fid n := by
  obtain ⟨r, c, F, G, h1, h2, h3⟩ := hEx _ h
  have E1 := RowsTok.ev_mul (RowsTok.ev_adj (RowsTok.ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) k 0)
    0 0) (RowsTok.ev_mat (mat := s.mat A) (rows := s.rows) (cols := s.cols) k 0) 0 0
  have m1 : mres (fOps (s.mat A)) s.rows s.cols (isoId k n).1 = some (s.cols k, s.cols k,
      fmul (s.cols k) (s.rows k) (s.cols k) (fadj (s.rows k) (s.cols k) (s.mat A k)) (s.mat A k)) :=
    RowsTok.mres_of_ev E1
  have m2 : mres (fOps (s.mat A)) s.rows s.cols (isoId k n).2 = some (n, n, fid n) :=
    RowsTok.mres_of_ev (RowsTok.ev_id (mat := s.mat A) (rows := s.rows) (cols := s.cols) n 0)
  rw [m1] at h1
  rw [m2] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨hn, -, rfl⟩ := h2
  rw [← hn, fbox_of_boxed (boxed_fmul _ _ _ _ _), fbox_of_boxed (boxed_fid _)] at h3
  exact ⟨hn.symm, h3⟩

/-- **The identities of a passing certificate of the odd branch in column form**: from the map tests of the listed
generators, the checks of the layout with the pull back of the tested word, its size identities, the carriers listed
by the layout and the further identities of the branch, with the carriers `V`, `V^∨` as the literal letters. -/
theorem odd_col_cert (hEx : s.Extra A)
    (hcat : CatSlots M)
    {Lz : List ℝ} (hL : s.Lits Lz A) (hcore : colsCore s lay P (oddPull cc) = true)
    (hX : ∀ e ∈ blkSz s lay, e ∈ s.extra) (hsorts : oddSortsOK lay = true)
    (hmore : ∀ e ∈ oddMore cc s lay, e ∈ s.extra) :
    ColCert M lay carIota (carNL cc) (oddPull cc) := by
  have hm : ∀ {l : Ids}, (l.all fun e => memE e s.extra) = true → ∀ e ∈ l, e ∈ s.extra := fun hl e he => by
    have h' := List.all_eq_true.1 hl e he
    simp only [memE, List.any_eq_true, decide_eq_true_eq] at h'
    obtain ⟨e', he', rfl⟩ := h'
    exact he'
  simp only [colsCore, Bool.and_eq_true] at hcore
  obtain ⟨⟨⟨⟨⟨⟨-, hcodes⟩, hrows⟩, hterms⟩, hgens⟩, hbas⟩, hids⟩ := hcore
  have hA : ActAll s := by
    intro c hc i hi
    have hm' : ∀ e ∈ actIds s c, e ∈ s.extra := fun e he => hX e (List.mem_append_right _
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨c, List.mem_range.2 (by omega), he⟩)))
    have h1 := OrdPal.sizeId_sizes hEx (hm' _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩))
    have h2 := OrdPal.sizeId_sizes hEx (hm' _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hbasis : BasisOK (s := s) (A := A) lay.1.2.2.2.1 :=
    OrdPal.basis_ucol hbas hL fun i hi => OrdPal.sizeId_sizes hEx (hX _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
  -- the sizes of the encoding slots of the carriers
  have hsort : ∀ x, s.rows (sortJ lay.1.2.2.2.2 (carIota x)) = s.csz (sortW lay.1.2.2.2.2 (carIota x)) ∧
      s.cols (sortJ lay.1.2.2.2.2 (carIota x)) = cc.2.2.1 ^ repDeg cc := fun x =>
    OrdPal.sizeId_sizes hEx (hmore _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨_, List.mem_range.2 (carIota_lt x), rfl⟩))))
  have hlu0 : luId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1 ∈ s.extra :=
    hmore _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hru0 : ruId s.view lay.1.2.2.2.1 lay.1.1 0 lay.1.1 ∈ s.extra :=
    hmore _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have heta := OrdPal.sizeId_sizes hEx (hmore _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) : sizeId lay.1.1 s.kdim 1 ∈ s.extra)
  have hlen : 2 ≤ lay.1.2.2.2.2.length := of_decide_eq_true hsorts
  exact
    { extra := hEx
      catSlot := hcat
      ids := hm hids
      codes := hcodes
      rows := hrows
      terms := hterms
      gens := hgens
      kpos := OrdPal.kpos_of_luId hEx hlu0
      act := hA
      eta_rows := heta.1
      eta_cols := heta.2
      basis := hbasis
      lu0 := hlu0
      ru0 := hru0
      sortLt := fun x => lt_of_lt_of_le (carIota_lt x) hlen
      sortRows := fun x => (hsort x).1
      lit := fun x => (hsort x).2.trans (repCard_eq cc)
      colSz := fun a ha => OrdPal.sizeId_sizes hEx (hX _ (List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩))) }

/-- **The encoding slots of the sorts have the sizes of their carrier words** (the further identities). -/
theorem odd_hsz (hEx : s.Extra A) (hmore : ∀ e ∈ oddMore cc s lay, e ∈ s.extra) :
    ∀ x, s.rows (iotaSlot cc x) = q ^ sortK cc x ∧ s.cols (iotaSlot cc x) = q := by
  intro x
  have h := OrdPal.sizeId_sizes (k := iotaSlot cc x) hEx (hmore _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 (sortIdx_lt cc x), rfl⟩))))
  rw [repCard_eq cc] at h
  exact h

/-- **The encoding slots of the sorts are isometries** (the further identities). -/
theorem odd_hio (hEx : s.Extra A) (hmore : ∀ e ∈ oddMore cc s lay, e ∈ s.extra) :
    ∀ x, fmul q (q ^ sortK cc x) q (fadj (q ^ sortK cc x) q (s.mat A (iotaSlot cc x))) (s.mat A (iotaSlot cc x)) =
      fid q := by
  intro x
  have h := isoId_iso (k := iotaSlot cc x) (n := cc.2.2.1 ^ repDeg cc) hEx (hmore _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 (sortIdx_lt cc x), rfl⟩))))
  rw [repCard_eq cc, (odd_hsz cc hEx hmore x).1] at h
  exact h.2

/-- **Literal states at `V_{L,0} V_{L,0}` lie in the tested span at a passing certificate of the odd branch**
(Sections 43 and 44, in column form through the carriers): from the map tests of the listed generators, the checks
of the layout at the palette of the cyclic datum with the pull back of the tested word, the checks of the branch,
the size identities and the further identities, given the span of the generated maps at the tested word
(`ColsGS`). -/
theorem oddColSpan_of_checks (hEx : s.Extra A)
    (hcat : CatSlots M)
    {Lz : List ℝ} (hL : s.Lits Lz A) (hz : NumC.val (envOf Lz) (zetaN cc.1) = zetaTwo cc.1)
    (hcore : colsCore s lay (oddPal cc) (oddPull cc) = true) (hchk : oddColsCheck cc s lay = true)
    (hX : ∀ e ∈ blkSz s lay, e ∈ s.extra) (hmore : ∀ e ∈ oddMore cc s lay, e ∈ s.extra)
    (S : Set FM) (hGS : ColsGS M lay S) :
    ∀ t : List (Fin (repDeg cc) → Fin cc.2.2.1) → ℂ,
      SymPlGH.Decision.Diagram.LitF (oddNL cc) (OddBase cc (sortO cc)) .empty
        (SymPlGH.Decision.Diagram.wT (sortO cc) [eS, eS]) 0 2 (fun y _ => t y) →
      SymPlGH.Decision.Diagram.flat (C := Fin (repDeg cc) → Fin cc.2.2.1) 2 0 (fun y _ => t y) ∈
        Submodule.span ℂ S := by
  have hC := odd_col_cert cc (M := M) hEx hcat hL hcore hX (oddColsCheck_spec cc hchk).2.2.1 hmore
  have hp : palOK (oddPal cc) s.view = true := by
    simp only [colsCore, Bool.and_eq_true] at hcore
    exact hcore.1.1.1.1.1.1
  exact oddColSpan cc hC hp hL hz hchk (odd_hsz cc hEx hmore) (odd_hio cc hEx hmore) S hGS

end Cert

end SymPlGH.Decision.Compile.Bal.OddPal
