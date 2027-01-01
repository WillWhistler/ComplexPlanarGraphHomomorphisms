module

public import SymPlGH.Paper.Section44WithinBoundsVB1Defs
public import SymPlGH.Decision.Compile.Bal.SkelCoverBal
public import SymPlGH.Decision.Spaces.Graded.SharpPairG

/-!
# Rule (VB1) on the skeleton of the proof of Theorem 44.4

Section 41.4, (VB1), on the tables of the skeleton: the swaps, the passages and the actions are tables of slots of
their fixed sizes, the listed maps and the comparisons have remainder codes and slots in range, and the words of the
listed maps, of the comparisons and of the further tensors are words of exchangeable wires (`SkelTables`). The
balanced skeleton with declared slots has them (`skelTables_declShape`), and so has every extension of a shape that
has them (`SkelTables.extend`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Pair

/-! ### Words of exchangeable wires -/

/-- The letters of the tokens of a word in the two exchangeable letters are its letters. -/
theorem symLetters_encW : ∀ W : Word Bool, symLetters (encW (wmap Bool.toNat W)) = wlistL W
  | .empty => rfl
  | .letter b => by cases b <;> rfl
  | .tensor U V => by
    have hU := symLetters_encW U
    have hV := symLetters_encW V
    unfold symLetters at hU hV ⊢
    simp only [encW, List.filterMap_append, hU, hV]
    simp [wlistL]

/-- **The tokens of a right-nested word in the two exchangeable letters are a word of exchangeable wires.** -/
theorem symTok_canonL (l : List Bool) : SymTok (encW (wmap Bool.toNat (canonL l))) := by
  unfold SymTok
  rw [symLetters_encW, wlistL_canonL]

/-- Renaming the two exchangeable letters to indices below `2` and reading the indices is reading the letters. -/
theorem wN_wmap_boolFin : ∀ W : Word Bool, wN (wmap boolFin W) = wmap Bool.toNat W
  | .empty => rfl
  | .letter b => rfl
  | .tensor U V => by simp only [wmap, wN, wN_wmap_boolFin U, wN_wmap_boolFin V]

/-! ### The tables of the skeleton -/

/-- **The tables of a skeleton** (Section 41.4, (VB1)). -/
structure SkelTables (s : Shape) : Prop where
  swaps : TableIn (List.range s.mats.length) s.nsym s.nsym s.swaps
  remPass : TableIn (List.range s.mats.length) s.nsym s.nrem s.remPass
  actL : TableIn (List.range s.mats.length) (s.dims.length + 1) s.kdim s.actL
  actR : TableIn (List.range s.mats.length) (s.dims.length + 1) s.kdim s.actR
  bmaps : ∀ b ∈ s.bmaps, b.1 ≤ s.nrem ∧ b.2.1 ≤ s.nrem ∧ b.2.2.2 < s.mats.length
  eblocks : s.eblocks.length ≤ s.nrem + 1 ∧ ∀ row ∈ s.eblocks, row.length ≤ s.nrem ∧
    ∀ blk ∈ row, ∀ x ∈ blk, x.1 ≤ s.nrem ∧ x.2.2 < s.mats.length
  symGens : ∀ t ∈ s.symGens, t.2.2 < s.mats.length ∧ SymTok t.1 ∧ SymTok t.2.1
  symToks : (∀ b ∈ s.bmaps, SymTok b.2.2.1) ∧ ∀ row ∈ s.eblocks, ∀ blk ∈ row, ∀ x ∈ blk, SymTok x.2.1
  /-- The two exchangeable letters. -/
  nsym_eq : s.nsym = 2

theorem TableIn.mono_range {r c n m : ℕ} {t : List (List ℕ)} (h : TableIn (List.range n) r c t) (hnm : n ≤ m) :
    TableIn (List.range m) r c t :=
  ⟨h.1, fun row hr => ⟨(h.2 row hr).1, fun x hx =>
    List.mem_range.2 ((List.mem_range.1 ((h.2 row hr).2 x hx)).trans_le hnm)⟩⟩

/-- **The tables of a skeleton are those of its extensions.** -/
theorem SkelTables.extend {s : Shape} (h : SkelTables s) (tl : List DSlot) (extra : List (List MTok × List MTok)) :
    SkelTables (s.extend tl extra) := by
  have hle : s.mats.length ≤ (s.extend tl extra).mats.length := by
    show s.mats.length ≤ (s.mats ++ tl.map DSlot.entry).length
    simp
  exact ⟨h.swaps.mono_range hle, h.remPass.mono_range hle, h.actL.mono_range hle, h.actR.mono_range hle,
    fun b hb => ⟨(h.bmaps b hb).1, (h.bmaps b hb).2.1, (h.bmaps b hb).2.2.trans_le hle⟩,
    ⟨h.eblocks.1, fun row hr => ⟨(h.eblocks.2 row hr).1, fun blk hb x hx =>
      ⟨((h.eblocks.2 row hr).2 blk hb x hx).1, ((h.eblocks.2 row hr).2 blk hb x hx).2.trans_le hle⟩⟩⟩,
    fun t ht => ⟨(h.symGens t ht).1.trans_le hle, (h.symGens t ht).2⟩, h.symToks, h.nsym_eq⟩

/-- **The tables of a shape do not depend on its queries.** -/
theorem SkelTables.withQueries {s : Shape} (h : SkelTables s) (q : List (List ℕ × List ℕ × List (List ℕ))) :
    SkelTables (s.withQueries q) :=
  ⟨h.swaps, h.remPass, h.actL, h.actR, h.bmaps, h.eblocks, h.symGens, h.symToks, h.nsym_eq⟩

/-! ### Numbered tables -/

theorem rows_numLL {α : Type} : ∀ (o : ℕ) (L : List (List α)), ∀ r ∈ numLL o L, ∃ l ∈ L, r.length = l.length
  | _, [], r, h => by simp [numLL] at h
  | o, l :: L, r, h => by
    simp only [numLL, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨l, List.mem_cons_self, ?_⟩
      have := congrArg List.length (map_fst_numFrom o l)
      rwa [List.length_map] at this
    · obtain ⟨l', hl', e⟩ := rows_numLL (o + l.length) L r h
      exact ⟨l', List.mem_cons_of_mem _ hl', e⟩

theorem rows_numLLL {α : Type} : ∀ (o : ℕ) (E : List (List (List α))), ∀ R ∈ numLLL o E, ∃ Rr ∈ E,
    R.length = Rr.length
  | _, [], R, h => by simp [numLLL] at h
  | o, Rr :: E, R, h => by
    simp only [numLLL, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Rr, List.mem_cons_self, length_numLL _ _⟩
    · obtain ⟨R', hR', e⟩ := rows_numLLL (o + Rr.flatten.length) E R h
      exact ⟨R', List.mem_cons_of_mem _ hR', e⟩

/-- **A numbered table of slots** of the stated sizes, with slots below `N`. -/
theorem tableIn_numLL {α : Type} {L : List (List α)} {o r c N : ℕ} (hL : L.length = r)
    (hrow : ∀ l ∈ L, l.length = c) (hslot : ∀ i (t : α), L.flatten[i]? = some t → o + i < N) :
    TableIn (List.range N) r c ((numLL o L).map (List.map Prod.snd)) := by
  refine ⟨by rw [List.length_map, length_numLL, hL], fun row hrow' => ?_⟩
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hrow'
  obtain ⟨l, hl, e⟩ := rows_numLL o L r' hr'
  refine ⟨by rw [List.length_map, e, hrow l hl], fun x hx => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2⟩ := mem_numLL hr' hz
  have := hslot _ _ h2
  rw [Nat.add_sub_cancel' h1] at this
  exact List.mem_range.2 this

/-- A slot found in a list is below its length. -/
theorem slot_lt_of_getElem? {α : Type} {l : List α} {i : ℕ} {t : α} (h : l[i]? = some t) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

/-! ### The balanced skeleton with declared slots -/

section Decl

universe u v

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Run SymPlGH.Decision.Spaces.Sharp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}
variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))
  (hs : List DSlot) (qs : List (List ℕ × List ℕ × List (List ℕ)))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The entries of the blocks of the balanced skeleton: remainder codes in range, right-nested words. -/
theorem eb_entries (hEw : ∀ i l, ∀ x ∈ E.blocks i l, ∃ l', x.2.1 = canonL l') :
    ∀ z ∈ ((SK).eb.map List.flatten).flatten, z.1 ≤ dims.length - 2 ∧ SymTok z.2.1 := by
  intro z hz
  simp only [balSkel, List.mem_flatten, List.mem_map, List.mem_range] at hz
  obtain ⟨_, ⟨_, ⟨c, -, rfl⟩, rfl⟩, hz⟩ := hz
  simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hz
  obtain ⟨_, ⟨l, rfl⟩, hz⟩ := hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  refine ⟨fcode_le _, ?_⟩
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
  obtain ⟨l', hl'⟩ := hEw _ _ y0 hy0
  show SymTok (encW (wN (wmap boolFin y0.2.1)))
  rw [wN_wmap_boolFin]
  exact (congrArg (fun W => SymTok (encW (wmap Bool.toNat W))) hl').mpr (symTok_canonL l')

/-- **The tables of the balanced skeleton with declared slots** (Section 41.4, (VB1)): when the words of the
further tensors, of the listed maps and of the blocks are right-nested. -/
theorem skelTables_declShape (hlen : consts.length = hs.length)
    (hsg : ∀ g ∈ sg, (∃ l, g.1 = canonL l) ∧ ∃ l, g.2.1 = canonL l)
    (hbw : ∀ i j (x : bs.idx i j), ∃ l, bs.word x = canonL l)
    (hEw : ∀ i l, ∀ x ∈ E.blocks i l, ∃ l', x.2.1 = canonL l') :
    SkelTables (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs) := by
  have hN : (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).mats.length =
      (SK).slots.length := by
    show (declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs).length = _
    exact length_declMats dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs hlen
  have hnrem : (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).nrem = dims.length - 2 := rfl
  have hnsym : (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).nsym = 2 := rfl
  have hdims : (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).dims = dims := rfl
  have hkdim : (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).kdim = F.k := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnsym⟩
  · rw [hN, hnsym]
    refine tableIn_numLL (by simp [balSkel]) (fun l hl => ?_)
      (fun i t h => slot_lt_of_getElem? (Skel.slots_sw h))
    simp only [balSkel, List.mem_map] at hl
    obtain ⟨a, -, rfl⟩ := hl
    simp
  · rw [hN, hnsym, hnrem]
    refine tableIn_numLL (by simp [balSkel]) (fun l hl => ?_)
      (fun i t h => slot_lt_of_getElem? (Skel.slots_rp h))
    simp only [balSkel, List.mem_map] at hl
    obtain ⟨a, -, rfl⟩ := hl
    simp
  · rw [hN, hdims, hkdim]
    refine tableIn_numLL (by simp [balSkel]) (fun l hl => ?_)
      (fun i t h => slot_lt_of_getElem? (Skel.slots_al h))
    simp only [balSkel, List.mem_map] at hl
    obtain ⟨a, -, rfl⟩ := hl
    simp
  · rw [hN, hdims, hkdim]
    refine tableIn_numLL (by simp [balSkel]) (fun l hl => ?_)
      (fun i t h => slot_lt_of_getElem? (Skel.slots_ar h))
    simp only [balSkel, List.mem_map] at hl
    obtain ⟨a, -, rfl⟩ := hl
    simp
  · intro c hc
    obtain ⟨b, hb, h1, h2, -, h4⟩ := Skel.bmap_mem hc
    rw [hN, hnrem, h1, h2]
    simp only [balSkel, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨i, -, j, -, x, -, rfl⟩ := hb
    refine ⟨?_, ?_, slot_lt_of_getElem? h4⟩
    · cases i with
      | none => exact Nat.zero_le _
      | some l => exact (e l).isLt
    · cases j with
      | none => exact Nat.zero_le _
      | some l => exact (e l).isLt
  · refine ⟨?_, fun row hrow => ?_⟩
    · show ((numLLL (SK).o₄ (SK).eb).map _).length ≤ _
      rw [List.length_map, length_numLLL]
      simp only [balSkel, List.length_map, List.length_range]
      rw [hnrem]
      omega
    · obtain ⟨Rn, hRn, rfl⟩ := List.mem_map.1 hrow
      obtain ⟨Rr, hRr, e1⟩ := rows_numLLL _ _ Rn hRn
      refine ⟨?_, fun blk hblk x hx => ?_⟩
      · rw [List.length_map, e1, hnrem]
        simp only [balSkel, List.mem_map] at hRr
        obtain ⟨c, -, rfl⟩ := hRr
        simp
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hblk
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        obtain ⟨h1, h2⟩ := mem_numLLL hRn hr hz
        have hsl := Skel.slots_eb h2
        rw [Nat.add_sub_cancel' h1] at hsl
        rw [hN, hnrem]
        exact ⟨(eb_entries dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hEw z.1
          (List.mem_of_getElem? h2)).1, slot_lt_of_getElem? hsl⟩
  · intro t ht
    obtain ⟨g, hg, h1, h2, h3⟩ := Skel.symGen_mem ht
    rw [hN]
    simp only [balSkel, List.mem_map] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    refine ⟨slot_lt_of_getElem? h3, ?_, ?_⟩
    · obtain ⟨l, hl⟩ := (hsg g' hg').1
      rw [h1]
      exact (congrArg (fun W => SymTok (encW (wmap Bool.toNat W))) hl).mpr (symTok_canonL l)
    · obtain ⟨l, hl⟩ := (hsg g' hg').2
      rw [h2]
      exact (congrArg (fun W => SymTok (encW (wmap Bool.toNat W))) hl).mpr (symTok_canonL l)
  · refine ⟨fun c hc => ?_, fun row hrow blk hblk x hx => ?_⟩
    · obtain ⟨b, hb, -, -, h3, -⟩ := Skel.bmap_mem hc
      rw [h3]
      simp only [balSkel, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨i, -, j, -, x, -, rfl⟩ := hb
      obtain ⟨l, hl⟩ := hbw i j x
      exact (congrArg (fun W => SymTok (encW (wmap Bool.toNat W))) hl).mpr (symTok_canonL l)
    · obtain ⟨Rn, hRn, rfl⟩ := List.mem_map.1 hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hblk
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      obtain ⟨-, h2⟩ := mem_numLLL hRn hr hz
      exact (eb_entries dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hEw z.1
        (List.mem_of_getElem? h2)).2

end Decl

/-! ### The generators of the whole category are the generators of the plain calculus -/

/-- The words of a generator: its source and target codes. -/
def endpoints (x : List ℕ × List ℕ × ℕ) : List ℕ × List ℕ := (x.1, x.2.1)

/-- **The generators of the whole category of a shape are those of its plain calculus**, word by word, up to order
(Section 44.2). -/
def CatSharp (s : Shape) : Prop := (s.catGens.map endpoints).Perm (s.sharpItems.map endpoints)

/-- A shape whose generators of the whole category are those of its plain calculus has at most as many of them, each
with the words of a generator of the plain calculus. -/
theorem CatSharp.catGens {s : Shape} (h : CatSharp s) : s.catGens.length ≤ s.sharpItems.length ∧
    ∀ e ∈ s.catGens, ∃ x ∈ s.sharpItems, e.1 = x.1 ∧ e.2.1 = x.2.1 := by
  refine ⟨by simpa using h.length_eq.le, fun e he => ?_⟩
  obtain ⟨x, hx, hxe⟩ := List.mem_map.1 (h.mem_iff.1 (List.mem_map_of_mem he))
  exact ⟨x, hx, (Prod.mk.inj hxe).1.symm, (Prod.mk.inj hxe).2.symm⟩

section CatSharpDecl

universe u' v'

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Run SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Graded

set_option smartUnfolding false

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}
variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))
  (hs : List DSlot) (qs : List (List ℕ × List ℕ × List (List ℕ)))

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

/-- The codes of a generator of the whole category. -/
abbrev gEnds (g : Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) : List ℕ × List ℕ :=
  (gcodes e g.1, gcodes e g.2.1)

/-- The values of an enumeration of a type equivalent to `Fin n` are a permutation of `range n`. -/
theorem perm_range_of_equiv {κ : Type} [Fintype κ] {n : ℕ} (e : κ ≃ Fin n) :
    ((Finset.univ : Finset κ).toList.map fun l => (e l).val).Perm (List.range n) := by
  rw [List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map fun a b h => e.injective (Fin.val_injective h))
    List.nodup_range]
  intro m
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_range]
  exact ⟨fun ⟨l, hl⟩ => hl ▸ (e l).isLt, fun h => ⟨e.symm ⟨m, h⟩, by simp⟩⟩

/-- The optional remainders listed by an enumeration are those listed by the equivalence. -/
theorem perm_univ_finRange {κ : Type} [Fintype κ] {n : ℕ} (e : κ ≃ Fin n) :
    ((Finset.univ : Finset κ).toList).Perm ((List.finRange n).map e.symm) := by
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((List.nodup_finRange n).map e.symm.injective)]
  intro l
  simp only [Finset.mem_toList, Finset.mem_univ, List.mem_map, List.mem_finRange, true_and, true_iff]
  exact ⟨e l, by simp⟩

theorem perm_optList_remIdx {κ : Type} [Fintype κ] {n : ℕ} (e : κ ≃ Fin n) :
    (optList (Finset.univ : Finset κ).toList).Perm (remIdx e) := by
  refine List.Perm.cons none ?_
  rw [show (List.finRange n).map (some ∘ e.symm) = ((List.finRange n).map e.symm).map some from by
    rw [List.map_map]]
  exact List.Perm.map some (perm_univ_finRange e)

/-- Lists related entrywise have equal images under functions that agree on related entries. -/
theorem map_eq_of_forall₂ {α β γ : Type*} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (H : ∀ a b, R a b → f a = g b) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.map f = l₂.map g
  | _, _, .nil => rfl
  | _, _, .cons hab hl => by rw [List.map_cons, List.map_cons, H _ _ hab, map_eq_of_forall₂ H hl]

/-- The remainder codes in order are the codes of the listed remainders. -/
theorem range_succ_eq_remIdx {κ : Type} {n : ℕ} (e : κ ≃ Fin n) :
    List.range (n + 1) = (remIdx e).map (rcode e) := by
  rw [List.range_succ_eq_map, remIdx, List.map_cons, List.map_map]
  refine congrArg _ ?_
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp [rcode]

theorem range_eq_finRange_symm {κ : Type} {n : ℕ} (e : κ ≃ Fin n) :
    List.range n = ((List.finRange n).map e.symm).map fun l => (e l).val := by
  rw [List.map_map, ← List.map_coe_finRange_eq_range]
  refine List.map_congr_left fun k _ => ?_
  simp

/-- A flat map of singletons under a condition that always holds is a map. -/
theorem flatMap_ite_singleton {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ (l : List α), (∀ a ∈ l, p a = true) → (l.flatMap fun a => if p a then [f a] else []) = l.map f
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, ite_of (h a List.mem_cons_self), flatMap_ite_singleton p f l
      (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.map_cons, List.singleton_append]

/-- Reading the entries of a numbered list. -/
theorem map_numFrom_fst {α β : Type} (f : α → β) (o : ℕ) (l : List α) :
    (numFrom o l).map (fun z => f z.1) = l.map f := by
  rw [show (fun z : α × ℕ => f z.1) = f ∘ Prod.fst from rfl, ← List.map_map, map_fst_numFrom]

set_option maxHeartbeats 4000000 in
/-- **The generators of the sharp data are the generators of the plain calculus of the balanced skeleton**, word by
word, up to order. -/
theorem sharpList_perm [Fintype κ] :
    ((sharpList (centralPassages R Z) E bs sg [true, false] Finset.univ.toList (lidxOf bs hbs)).map
      (gEnds dims e)).Perm ((SK).shape.sharpItems.map endpoints) := by
  unfold sharpList Shape.sharpItems
  simp only [List.map_append]
  have hns : (SK).shape.nsym = 2 := rfl
  have hnr : (SK).shape.nrem = dims.length - 2 := rfl
  refine List.Perm.append (List.Perm.append (List.Perm.append (List.Perm.append ?_ ?_) ?_) ?_) ?_
  · rw [hns]
    simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.map_append,
      List.range_succ, List.range_zero, List.nil_append, List.append_nil, gEnds, gcodes, leaves, lcode, endpoints,
      List.cons_append, Option.elim, Bool.toNat_true, Bool.toNat_false]
    decide
  · rw [hns, hnr, List.map_flatMap, List.map_flatMap]
    have hP : ∀ a : Bool, (Finset.univ.toList.map fun l =>
        (⟨.tensor (.letter (.inl a)) (.letter (.inr l)), .tensor (.letter (.inr l)) (.letter (.inl a)),
          (centralPassages R Z).remPass a l⟩ : Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)).map
          (gEnds dims e) =
        (Finset.univ.toList.map fun l => (e l).val).map fun m => ([a.toNat + 1, 2 + m + 1], [2 + m + 1, a.toNat + 1]) := by
      intro a
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun l _ => ?_
      cases a <;> rfl
    refine List.Perm.trans (List.Perm.flatMap_left (g := fun a : Bool => (List.range (dims.length - 2)).map
      fun m => ([a.toNat + 1, 2 + m + 1], [2 + m + 1, a.toNat + 1])) _ fun a _ => ?_) ?_
    · rw [hP a]
      exact (perm_range_of_equiv e).map _
    · rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Bool.toNat_true,
        Bool.toNat_false]
      exact List.perm_append_comm.trans (List.Perm.append (List.Perm.of_eq (List.map_congr_left fun m _ => rfl))
        (List.Perm.of_eq (List.map_congr_left fun m _ => rfl)))
  · rw [hnr, hns]
    simp only [List.map_flatMap, List.map_map]
    rw [range_succ_eq_remIdx e, range_eq_finRange_symm e, List.flatMap_map]
    simp only [List.flatMap_map]
    refine List.Perm.trans (l₂ := (optList (Finset.univ : Finset κ).toList).flatMap fun i =>
      (Finset.univ : Finset κ).toList.flatMap fun l => (E.blocks i l).map fun x0 =>
        ([(SK).shape.rcode (i.map e), 2 + (e l).val + 1],
          (SK).shape.rl (x0.1.map e) ++ (SK).shape.sl (wmap boolFin x0.2.1))) ?_ ?_
    · refine List.Perm.of_eq (List.flatMap_congr fun i _ => List.flatMap_congr fun l _ =>
        List.map_congr_left fun x _ => ?_)
      simp only [Function.comp_apply, gEnds]
      rw [gcodes_normW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra,
        show gcodes e (.tensor (remW Bool i) (.letter (.inr l))) = gcodes e (remW Bool i) ++ [2 + (e l).val + 1] by
          simp only [gcodes, leaves, List.map_append]; rfl,
        gcodes_remW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
      rfl
    · refine List.Perm.trans (List.Perm.flatMap_left _ fun i _ => List.Perm.flatMap_right _ (perm_univ_finRange e))
        (List.Perm.trans (List.Perm.flatMap_right _ (perm_optList_remIdx e)) (List.Perm.of_eq ?_))
      refine List.flatMap_congr fun i _ => ?_
      rw [List.flatMap_map]
      refine List.flatMap_congr fun a _ => ?_
      have hrel := blocks_rel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra (i.map e) (e (e.symm a))
      rw [ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, balE] at hrel
      erw [Decompositions.blocks_mapR] at hrel
      refine (map_eq_of_forall₂ (fun x0 y h => ?_) (List.forall₂_map_left_iff.mp hrel))
      have h1 : (SK).shape.odec (rcode e i) = i.map e := by
        rw [← ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, ocode_eq_fcode, odec_fcode]
        rfl
      have h2 : (SK).shape.odec (fcode (x0.1.map e : Option (SK).shape.Rem)) = x0.1.map e :=
        odec_fcode dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra _
      have h3 : (SK).shape.canonS (encW (wN (wmap boolFin x0.2.1))) = wmap boolFin x0.2.1 :=
        (SK).shape.canonS_encW _
      simp only [Function.comp_apply, endpoints]
      rw [h.1, h.2.1]
      show _ = ([(SK).shape.rcode ((SK).shape.odec (rcode e i)), _],
        (SK).shape.rcode ((SK).shape.odec (fcode (x0.1.map e : Option (SK).shape.Rem))) ::
          (SK).shape.sl ((SK).shape.canonS (encW (wN (wmap boolFin x0.2.1)))))
      rw [h1, h2, h3]
      rfl
  · have hbok : ∀ b ∈ (SK).shape.bmaps, (SK).shape.bok b = true := by
      intro c hc
      obtain ⟨b, hb, h1, h2, -, -⟩ := Skel.bmap_mem hc
      simp only [balSkel, List.mem_flatMap, List.mem_map] at hb
      obtain ⟨i, -, j, -, x, -, rfl⟩ := hb
      have hi : rcode e i ≤ dims.length - 2 := by
        cases i with
        | none => exact Nat.zero_le _
        | some l => exact (e l).isLt
      have hj : rcode e j ≤ dims.length - 2 := by
        cases j with
        | none => exact Nat.zero_le _
        | some l => exact (e l).isLt
      simp only [Shape.bok, Bool.and_eq_true, decide_eq_true_eq, hnr, h1, h2]
      exact ⟨hi, hj⟩
    rw [flatMap_ite_singleton _ _ _ hbok, List.map_map]
    let f : ℕ × ℕ × List ℕ × Slot → List ℕ × List ℕ := fun b =>
      ((SK).shape.rcode ((SK).shape.odec b.1) :: (SK).shape.sl ((SK).shape.canonS b.2.2.1),
        [(SK).shape.rcode ((SK).shape.odec b.2.1)])
    rw [show (SK).shape.bmaps = (numFrom (SK).o₃ (SK).bm).map (fun b => (b.1.1, b.1.2.1, b.1.2.2.1, b.2)) from rfl,
      List.map_map]
    refine List.Perm.trans ?_ (List.Perm.of_eq (map_numFrom_fst f (SK).o₃ (SK).bm).symm)
    have hbm : (SK).bm = (remIdx e).flatMap fun i => (remIdx e).flatMap fun j =>
        (enumOf (bs.idx i j)).map fun x => (rcode e i, rcode e j, encW (wmap Bool.toNat (bs.word x)),
          slotOf dims hcard ((balΨ dims e A₀ Φ).bmapR rfl rfl (bs.map x))) := rfl
    have hod : ∀ i : Option κ, (SK).shape.odec (rcode e i) = i.map e := fun i => by
      rw [← ocode_map dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra, ocode_eq_fcode, odec_fcode]
      rfl
    rw [hbm, List.map_flatMap]
    simp only [List.map_flatMap, List.map_map]
    refine List.Perm.trans (l₂ := (optList (Finset.univ : Finset κ).toList).flatMap fun i =>
      (optList (Finset.univ : Finset κ).toList).flatMap fun j => (lidxOf bs hbs i j).map fun x =>
        ((SK).shape.rl (i.map e) ++ (SK).shape.sl (wmap boolFin (bs.word x)), [(SK).shape.rcode (j.map e)])) ?_ ?_
    · refine List.Perm.of_eq (List.flatMap_congr fun i _ => List.flatMap_congr fun j _ =>
        List.map_congr_left fun x _ => ?_)
      simp only [Function.comp_apply, gEnds]
      rw [gcodes_normW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra,
        gcodes_remW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
    · refine List.Perm.trans (List.Perm.flatMap_left _ fun i _ => List.Perm.flatMap_right _ (perm_optList_remIdx e))
        (List.Perm.trans (List.Perm.flatMap_right _ (perm_optList_remIdx e)) (List.Perm.of_eq ?_))
      refine List.flatMap_congr fun i _ => List.flatMap_congr fun j _ => List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply, f, hod]
      rw [canonS_toNat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
      rfl
  · refine List.Perm.of_eq ?_
    have hsy : (SK).shape.symGens = (numFrom (SK).o₅ (SK).sy).map fun g => (g.1.1, g.1.2.1, g.2) := rfl
    rw [hsy, List.map_map, List.map_map, List.map_map]
    rw [show ((endpoints ∘ fun e_1 => ((SK).shape.sl ((SK).shape.canonS e_1.1),
        (SK).shape.sl ((SK).shape.canonS e_1.2.1), e_1.2.2)) ∘ fun g : (List ℕ × List ℕ × Slot) × ℕ =>
        (g.1.1, g.1.2.1, g.2)) = fun z => (fun g : List ℕ × List ℕ × Slot =>
          ((SK).shape.sl ((SK).shape.canonS g.1), (SK).shape.sl ((SK).shape.canonS g.2.1))) z.1 from rfl]
    refine Eq.trans ?_ (map_numFrom_fst (fun g : List ℕ × List ℕ × Slot =>
      ((SK).shape.sl ((SK).shape.canonS g.1), (SK).shape.sl ((SK).shape.canonS g.2.1))) (SK).o₅ (SK).sy).symm
    have hsy2 : (SK).sy = sg.map fun g => (encW (wmap Bool.toNat g.1), encW (wmap Bool.toNat g.2.1),
        slotOf dims hcard ((balΨ dims e A₀ Φ).symR (U := g.1) (V := g.2.1) rfl rfl g.2.2)) := rfl
    rw [hsy2, List.map_map]
    refine List.map_congr_left fun g _ => ?_
    simp only [Function.comp_apply, gEnds]
    rw [canonS_toNat, canonS_toNat, gcodes_symW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra,
      gcodes_symW dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra]
    rfl

/-- **The generators of the whole category of the balanced skeleton with declared slots are those of its plain
calculus** when they are the generators of the sharp data (Section 44.2). -/
theorem catSharp_declShape [Fintype κ]
    (hG : G = sharpList (centralPassages R Z) E bs sg [true, false] Finset.univ.toList (lidxOf bs hbs)) :
    CatSharp (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs) := by
  unfold CatSharp
  have h1 : (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).catGens.map endpoints =
      G.map (gEnds dims e) := declShape_cat dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs
  have h2 : (declShape dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra hs qs).sharpItems =
      (SK).shape.sharpItems := rfl
  rw [h1, h2]
  subst hG
  exact sharpList_perm dims e A₀ hcard Φ Z bs hbs E sg consts _ lit extra

end CatSharpDecl

end SymPlGH.Paper.PrintedRows
