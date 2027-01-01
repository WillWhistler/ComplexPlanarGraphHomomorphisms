module

public import SymPlGH.Decision.Even.CertKeys

@[expose] public section

attribute [local simp] Function.swap

/-!
# The closure of the lists of an even certificate

See Section 42. In the model of the augmented
shape of an even certificate whose sentence holds, the flat lists of the reached types (`flatL`) satisfy
the flat closure of `FlatClosure` for the alphabet, names and tensors of the certificate
(`flatClosure_of_extra`): every rule value on flat list tuples evaluates, through the decomposition tokens
of the certificate, to the left side of a closure identity of the augmented shape, whose right side is a
combination of the receiving list.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)

/-- Every remainder code of the even augmentation is at most the number of remainders of the shape. -/
theorem ocode_le (k : Option (evenAug s lay).Rem) : (evenAug s lay).ocode k ≤ s.nrem := by
  rcases k with _ | l
  · exact Nat.zero_le _
  · exact l.isLt

/-- Every remainder code of the even augmentation is a listed name. -/
theorem ocode_mem_names (k : Option (evenAug s lay).Rem) : (evenAug s lay).ocode k ∈ names s :=
  List.mem_range.mpr (Nat.lt_succ_of_le (ocode_le k))

variable (hok : LayOK s lay)
include hok

/-- The code of every reachable fill signature is among the listed fills. -/
theorem sigCode_mem_fills {sg : List ((alphaOf M Dt h hP hE lay).Kind ⊕ (alphaOf M Dt h hP hE lay).Old)}
    (hr : FillReach (alphaOf M Dt h hP hE lay) sg) : sigCode (s := evenAug s lay) sg ∈ lay.fills := by
  rcases hr with rfl | ⟨π, hπ⟩
  · exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨lay.pieces.get π, List.get_mem _ π, ?_⟩)
    rw [List.mem_tails, ← sigCode_sig M Dt h hP hE hok π]
    exact hπ.map _

/-- **A reached type has its key among the keys.** -/
theorem keyOf_mem (t : JType (alphaOf M Dt h hP hE lay)) (hr : Reach (alphaOf M Dt h hP hE lay) t) :
    keyOf M Dt h hP hE t ∈ keys s lay := by
  rcases t with (⟨l, i⟩ | ⟨sg, i⟩) | (⟨l, i, j⟩ | ⟨sg, i, j⟩)
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hr
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_flatMap.mpr ⟨k.val, List.mem_range.mpr k.isLt, List.mem_map.mpr ⟨_, ocode_mem_names i, rfl⟩⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨_, sigCode_mem_fills M Dt h hP hE hok hr,
      List.mem_map.mpr ⟨_, ocode_mem_names i, rfl⟩⟩
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hr
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_flatMap.mpr ⟨k.val, List.mem_range.mpr k.isLt, List.mem_flatMap.mpr ⟨_, ocode_mem_names i,
      List.mem_map.mpr ⟨_, ocode_mem_names j, rfl⟩⟩⟩
  · refine List.mem_append_right _ ?_
    exact List.mem_flatMap.mpr ⟨_, sigCode_mem_fills M Dt h hP hE hok hr, List.mem_flatMap.mpr
      ⟨_, ocode_mem_names i, List.mem_map.mpr ⟨_, ocode_mem_names j, rfl⟩⟩⟩

omit hok in
/-- Every flat value of a join type is the matrix of one of its list slots. -/
theorem mem_flatL {t : JType (alphaOf M Dt h hP hE lay)} {V : FM} (hV : V ∈ flatL M Dt h hP hE t) :
    ∃ m < nOf s lay (keyOf M Dt h hP hE t), V = (evenAug s lay).mat A (listSlot s lay (keyOf M Dt h hP hE t) m) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hV
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  exact ⟨m, List.mem_range.mp hm, rfl⟩

omit hok in
/-- The number of entries of every key is at most the width of the layout. -/
theorem nOf_le_wid {key : Key} (hk : key ∈ keys s lay) : nOf s lay key ≤ wid s lay :=
  le_foldr_max (List.mem_map_of_mem hk)

omit hok in
/-- The list slot of a reached type evaluates to its matrix at the sizes of the type. -/
theorem ev_listSlot {key : Key} (hk : key ∈ keys s lay) {m : ℕ} (hm : m < nOf s lay key) :
    Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols (slotTok (listSlot s lay key m))
      (rowsK s lay key, colsK s lay key, (evenAug s lay).mat A (listSlot s lay key m)) := by
  have hmw := lt_of_lt_of_le hm (nOf_le_wid hk)
  have e := ev_slot (o := fOps ((evenAug s lay).mat A)) (rows := (evenAug s lay).rows)
    (cols := (evenAug s lay).cols) (listSlot s lay key m)
  rwa [evenAug_rows_listSlot s lay hk hmw, evenAug_cols_listSlot s lay hk hmw] at e

omit hok in
/-- Every list slot of a key is boxed to the sizes of the key. -/
theorem boxed_listSlot {key : Key} (hk : key ∈ keys s lay) {m : ℕ} (hm : m < nOf s lay key) :
    Boxed (rowsK s lay key) (colsK s lay key) ((evenAug s lay).mat A (listSlot s lay key m)) := by
  have hmw := lt_of_lt_of_le hm (nOf_le_wid hk)
  have := boxed_mat (evenAug s lay) A (listSlot s lay key m)
  rwa [evenAug_rows_listSlot s lay hk hmw, evenAug_cols_listSlot s lay hk hmw] at this

omit hok in
/-- The mark kind of the layout. -/
def mkOf : (alphaOf M Dt h hP hE lay).Kind := ⟨lay.mk, hok.mkLt⟩

/-- The numbering of the marked object has the listed dimension. -/
theorem pn_mk : ((numOf M Dt h hP hE lay).pn (mkOf M Dt h hP hE hok)).n = lay.kd lay.mk := rfl

/-- **Every vector of a reached flat list is stored.** -/
theorem flatL_stored (t : JType (alphaOf M Dt h hP hE lay)) (hr : Reach (alphaOf M Dt h hP hE lay) t)
    (G : FM) (hG : G ∈ flatL M Dt h hP hE t) : ∃ w, St (numOf M Dt h hP hE lay) (mkOf M Dt h hP hE hok) t w G := by
  obtain ⟨m, hm, rfl⟩ := mem_flatL M Dt h hP hE hG
  have hb := boxed_listSlot (A := A) (keyOf_mem M Dt h hP hE hok t hr) hm
  generalize (evenAug s lay).mat A (listSlot s lay (keyOf M Dt h hP hE t) m) = G at hb ⊢
  rcases t with (⟨l, i⟩ | ⟨sg, i⟩) | (⟨l, i, j⟩ | ⟨sg, i, j⟩)
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hr
    refine ⟨(Rep.read ((numOf M Dt h hP hE lay).hn i) ((numOf M Dt h hP hE lay).po (some k)) G)ᵀ, ?_⟩
    show Rep _ _ (Rep.read _ _ G)ᵀᵀ G
    rw [transpose_transpose]
    refine Rep.rep_read (hb.mono ?_ ?_)
    · rw [hn_n M Dt h hP hE hok]; rfl
    · rfl
  · refine ⟨(Rep.read ((numOf M Dt h hP hE lay).hn i) ((numOf M Dt h hP hE lay).sig sg) G)ᵀ, ?_⟩
    show Rep _ _ (Rep.read _ _ G)ᵀᵀ G
    rw [transpose_transpose]
    refine Rep.rep_read (hb.mono ?_ ?_)
    · rw [hn_n M Dt h hP hE hok]; rfl
    · exact (sig_n M Dt h hP hE hok sg).symm
  · obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hr
    refine ⟨(Rep.read ((numOf M Dt h hP hE lay).mcols (mkOf M Dt h hP hE hok) i j)
      ((numOf M Dt h hP hE lay).po (some k)) G)ᵀ, ?_⟩
    show Rep _ _ (Rep.read _ _ G)ᵀᵀ G
    rw [transpose_transpose]
    refine Rep.rep_read (hb.mono ?_ ?_)
    · show _ = ((numOf M Dt h hP hE lay).hn i).n * (((numOf M Dt h hP hE lay).pn _).n *
        ((numOf M Dt h hP hE lay).hn j).n)
      rw [hn_n M Dt h hP hE hok, hn_n M Dt h hP hE hok]; rfl
    · simp only [colsK, keyOf]; rfl
  · refine ⟨(Rep.read ((numOf M Dt h hP hE lay).mcols (mkOf M Dt h hP hE hok) i j)
      ((numOf M Dt h hP hE lay).sig sg) G)ᵀ, ?_⟩
    show Rep _ _ (Rep.read _ _ G)ᵀᵀ G
    rw [transpose_transpose]
    refine Rep.rep_read (hb.mono ?_ ?_)
    · show _ = ((numOf M Dt h hP hE lay).hn i).n * (((numOf M Dt h hP hE lay).pn _).n *
        ((numOf M Dt h hP hE lay).hn j).n)
      rw [hn_n M Dt h hP hE hok, hn_n M Dt h hP hE hok]; rfl
    · simp only [colsK, keyOf, Nat.reduceMod, one_ne_zero, ↓reduceIte]; exact (sig_n M Dt h hP hE hok sg).symm

omit hok in
/-- The flat rows of the decompositions of the name products: readings of the encoding blocks. -/
def DFof (i j : Option (evenAug s lay).Rem) (e : ((namesOf M Dt h hP hE).dec i j).β) : FM :=
  M.r.read ((encodings Dt.P Dt.E (.tensor (wordOf i) (wordOf j))).get e).2.2

omit hok in
/-- The flat rows of the decompositions of the old letters. -/
def BFof (o : (alphaOf M Dt h hP hE lay).Old) (b : ((alphaOf M Dt h hP hE lay).odec o).β) : FM :=
  M.r.read ((encodings Dt.P Dt.E (wordOf (some o))).get b).2.2

variable (hD : Dt.Matches) (hS : M.SlotsRead) (ht : TrivFlat M.r)
include hD hS ht

/-- Every decomposition entry between two remainders is read by its listed decomposition tokens. -/
theorem dec_at (i j : Option (evenAug s lay).Rem) (e : ((namesOf M Dt h hP hE).dec i j).β) :
    ∃ t : ℕ × List MTok, (decToks s ((evenAug s lay).ocode i) ((evenAug s lay).ocode j)).getD e.val (0, []) = t ∧
      e.val < (decToks s ((evenAug s lay).ocode i) ((evenAug s lay).ocode j)).length ∧
      t.1 = (evenAug s lay).ocode (((namesOf M Dt h hP hE).dec i j).name e) ∧
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols t.2
        (dimC s t.1, dimC s ((evenAug s lay).ocode i) * dimC s ((evenAug s lay).ocode j), DFof M Dt h hP hE i j e) := by
  have hF := forall₂_dec Dt hD hS ht hok.nsym hok.kdim hok.targets i j
  have he : e.val < (decToks s ((evenAug s lay).ocode i) ((evenAug s lay).ocode j)).length :=
    hF.length_eq ▸ e.isLt
  refine ⟨_, List.getD_eq_getElem _ _ he, he, ?_⟩
  exact hF.get e.isLt he

/-- Every decomposition entry of an old object is read by its listed decomposition tokens. -/
theorem odec_at (o : (alphaOf M Dt h hP hE lay).Old) (b : ((alphaOf M Dt h hP hE lay).odec o).β) :
    ∃ t : ℕ × List MTok, (odecToks s o.val).getD b.val (0, []) = t ∧ b.val < (odecToks s o.val).length ∧
      t.1 = (evenAug s lay).ocode (((alphaOf M Dt h hP hE lay).odec o).name b) ∧
      Ev (fOps ((evenAug s lay).mat A)) (evenAug s lay).rows (evenAug s lay).cols t.2
        (dimC s t.1, dimC s (o.val + 1), BFof M Dt h hP hE o b) := by
  have hF := forall₂_odec Dt hD hS ht hok.nsym hok.kdim hok.targets o
  have hb : b.val < (odecToks s o.val).length := hF.length_eq ▸ b.isLt
  refine ⟨_, List.getD_eq_getElem _ _ hb, hb, ?_⟩
  exact hF.get b.isLt hb

end SymPlGH.Decision.Even.Cert
