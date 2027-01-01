module

public import SymPlGH.Paper.Section14PlusDiscRotSidesImg
public import SymPlGH.Paper.Section14PlusDiscRotMoves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRoot

/-!
# The images of the letters of the sides of the map of a rotated form (Section 14.10, Lemma 14.47)

The parts of the sides of the expansion of the map of a rotated form are identities of ports, the transports of a
current past ports and the sides written as transports with their current legs bent. Their letters lie on the wires of
the ports and on the segments of the transported current; giving each port letter the image `pI t u` (the letter `u`
of the port `t`) and each segment the image `sI m` (the current after the ports from the `m`-th on), the two letters
of every band and of every crossing or reader step have the same image (`PieceImg`):

* `PieceImg.idPorts`: the identities of ports, whose images are `sidePortW pI t ps`;
* `PieceImg.transB`, `PieceImg.transF`: the transport past one port and past a list of ports, the passing letters of
  the tables being port letters, the current read after each table the next segment;
* `PieceImg.sideT`: a side written as the transport with its current legs bent, from the source of the side (the
  segment `0`) and the ports to the ports and the target of the side (the segment `n`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝑊" => Cat.plusProgram ws

/-! ## The images of the ports and of the segments -/

/-- **The images read along the identities of the ports `ps`**, the first with the port number `t`. -/
def sidePortW {α : Type} (pI : ℕ → ℕ → α) : ℕ → List (ℕ × Bool) → List α
  | _, [] => []
  | t, p :: ps => (List.range (portWordAt (𝑊) p).length).map (pI t) ++ sidePortW pI (t + 1) ps

/-- The images at the identities of ports from the leaf `o`, the first with the port number `t`. -/
def sideIdImg {α : Type} (pI : ℕ → ℕ → α) (t o : ℕ) (x : ℕ × ℕ) : α := pI (t + (x.1 - o)) x.2

/-- **The images at the transport past the port `t` with `n` letters** at the leaf `o` (table, reader, identity):
the port letters, the current `sI (t + 1)` entering and the current `sI t` leaving. -/
def sideTbImg {α : Type} (n : ℕ) (pI : ℕ → ℕ → α) (sI : ℕ → α) (t o : ℕ) (x : ℕ × ℕ) : α :=
  if x.1 = o then
    (if x.2 < n then pI t x.2 else if x.2 = n then sI (t + 1) else if x.2 = n + 1 then sI t else pI t (x.2 - (n + 2)))
  else if x.1 = o + 1 then sI t else pI t x.2

/-- The number of leaves of the transport past a list of ports. -/
def sideTfLeaves : List (ℕ × Bool) → ℕ
  | [] => 1
  | [_] => 3
  | _ :: b :: L => 1 + sideTfLeaves (b :: L) + 3 + (b :: L).length

/-- **The images at the transport past the ports `D`** from the port number `t` at the leaf `o`. -/
def sideTfImg {α : Type} (pI : ℕ → ℕ → α) (sI : ℕ → α) : List (ℕ × Bool) → ℕ → ℕ → ℕ × ℕ → α
  | [], t, _, _ => sI t
  | [a], t, o, x => sideTbImg (portWordAt (𝑊) a).length pI sI t o x
  | a :: b :: L, t, o, x =>
      if x.1 = o then pI t x.2
      else if x.1 < o + 1 + sideTfLeaves (b :: L) then sideTfImg pI sI (b :: L) (t + 1) (o + 1) x
      else if x.1 < o + 4 + sideTfLeaves (b :: L) then sideTbImg (portWordAt (𝑊) a).length pI sI t (o + 1 + sideTfLeaves (b :: L)) x
      else sideIdImg pI (t + 1) (o + 4 + sideTfLeaves (b :: L)) x

/-- **The words of the tables of a transport past one port**: one letter more than the port, on both sides. -/
def SideTBOk (a : ℕ × Bool) (M : ℕ) : Prop :=
  (portWordAt (𝑊) (Cat.transAddr ws a.1 a.2 (M, false) true, false)).length = (portWordAt (𝑊) a).length + 1 ∧
  (portWordAt (𝑊) (Cat.transAddr ws a.1 a.2 (Cat.trW (portWordAt (𝑊) a) M, false) false, false)).length =
    (portWordAt (𝑊) a).length + 1

/-- **The words of the tables of a transport past a list of ports.** -/
def SideTFOk : List (ℕ × Bool) → ℕ → Prop
  | [], M => (portWordAt (𝑊) (Cat.leafAddr ws (M, false), false)).length = 1
  | [a], M => SideTBOk Cat ws a M
  | a :: b :: L, M => SideTBOk Cat ws a (Cat.trF ws (b :: L) M) ∧ SideTFOk (b :: L) M

theorem sideLc_idPorts_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
    leafCount (Cat.idPorts ws (p :: ps)) = (p :: ps).length := by
  induction ps generalizing p with
  | nil => rfl
  | cons q ps ih =>
      change leafCount (CExpr.identity p) + leafCount (Cat.idPorts ws (q :: ps)) = _
      rw [ih]; simp [leafCount]; omega

theorem leafCount_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), leafCount (Cat.transF ws D M) = sideTfLeaves D
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: L, M => by
      change leafCount (CExpr.identity a) + leafCount (Cat.transF ws (b :: L) M) +
        (leafCount (Cat.transB ws a (Cat.trF ws (b :: L) M)) + leafCount (Cat.idPorts ws (b :: L))) = _
      rw [leafCount_transF (b :: L) M, sideLc_idPorts_cons]
      simp [leafCount, PlusCatalogue.transB, sideTfLeaves]
      omega

theorem occFree_transB (a : ℕ × Bool) (M : ℕ) : OccFree (Cat.transB ws a M) = true := rfl

theorem occFree_transF : ∀ (D : List (ℕ × Bool)) (M : ℕ), OccFree (Cat.transF ws D M) = true
  | [], _ => rfl
  | [a], M => occFree_transB Cat ws a M
  | a :: b :: L, M => by
      simp only [PlusCatalogue.transF, OccFree, occFree_transF (b :: L) M, occFree_transB,
        occFree_idPorts Cat ws, Bool.and_self]

/-! ## The pieces -/

variable {ws} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {cT : CExpr P.R.signature}
  {img : ℕ × ℕ → ℕ × ℕ} {pI : ℕ → ℕ → ℕ × ℕ} {sI : ℕ → ℕ × ℕ}

theorem range_map_congr {n : ℕ} {f g : ℕ → ℕ × ℕ} (h : ∀ u < n, f u = g u) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun u hu => h u (List.mem_range.mp hu)

/-- **The identities of ports.** -/
theorem PieceImg.idPorts : ∀ (ps : List (ℕ × Bool)) (t o : ℕ) {i vb : ℕ},
    PosAt cT (Cat.idPorts ws ps) o i vb →
    (∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount (Cat.idPorts ws ps) → img x = sideIdImg pI t o x) →
    PieceImg (𝑊) passes cT img (Cat.idPorts ws ps) o (sidePortW Cat ws pI t ps) (sidePortW Cat ws pI t ps)
  | [], t, o, _, _, hp, _ => by
      refine (PieceImg.identity hp).congr ?_ ?_ <;> simp [sidePortW, portWordAt_emptyLeaf Cat ws]
  | [p], t, o, _, _, hp, h => by
      refine (PieceImg.identity hp).congr ?_ ?_ <;>
      · simp only [sidePortW, List.append_nil]
        exact range_map_congr fun u _ => by rw [h (o, u) le_rfl (by simp [PlusCatalogue.idPorts, leafCount])]; simp [sideIdImg]
  | p :: q :: ps, t, o, _, _, hp, h => by
      have h1 := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hp.tens_l
      have h2 := PieceImg.idPorts (q :: ps) (t + 1) (o + 1) hp.tens_r (fun x h1 h2 => by
        rw [h x (by omega) (by simp only [PlusCatalogue.idPorts, leafCount] at h2 ⊢; omega)]
        simp only [sideIdImg]; congr 1; omega)
      have hc : PieceImg (𝑊) passes cT img (Cat.idPorts ws (p :: q :: ps)) o
          ((List.range (portWordAt (𝑊) p).length).map (fun u => img (o, u)) ++ sidePortW Cat ws pI (t + 1) (q :: ps))
          ((List.range (portWordAt (𝑊) p).length).map (fun u => img (o, u)) ++ sidePortW Cat ws pI (t + 1) (q :: ps)) :=
        PieceImg.tensor h1 h2
      have he : (List.range (portWordAt (𝑊) p).length).map (fun u => img (o, u)) =
          (List.range (portWordAt (𝑊) p).length).map (pI t) :=
        range_map_congr fun u _ => by
          rw [h (o, u) le_rfl (by simp only [PlusCatalogue.idPorts, leafCount]; omega)]; simp [sideIdImg]
      rw [he] at hc
      exact hc

theorem sideTbImg_src {n : ℕ} {t o u : ℕ} (hu : u < n) : sideTbImg n pI sI t o (o, u) = pI t u := by
  simp [sideTbImg, hu]

theorem sideTbImg_in {n : ℕ} {t o : ℕ} : sideTbImg n pI sI t o (o, n) = sI (t + 1) := by
  simp [sideTbImg]

theorem sideTbImg_out {n : ℕ} {t o : ℕ} : sideTbImg n pI sI t o (o, n + 1) = sI t := by
  simp [sideTbImg]

theorem sideTbImg_tgt {n : ℕ} {t o u : ℕ} : sideTbImg n pI sI t o (o, n + 2 + u) = pI t u := by
  simp only [sideTbImg, if_true]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  congr 1; omega

theorem sideTbImg_read {n : ℕ} {t o b : ℕ} : sideTbImg n pI sI t o (o + 1, b) = sI t := by
  simp [sideTbImg]

theorem sideTbImg_id {n : ℕ} {t o u : ℕ} : sideTbImg n pI sI t o (o + 2, u) = pI t u := by
  simp only [sideTbImg]
  rw [if_neg (by omega), if_neg (by omega)]

/-- **The transport past one port**: the port letters pass the table, the current entering is the segment `t + 1`, the
current read after the table the segment `t`. -/
theorem PieceImg.transB (a : ℕ × Bool) (M t o : ℕ) {i vb : ℕ} (hp : PosAt cT (Cat.transB ws a M) o i vb)
    (hok : SideTBOk Cat ws a M)
    (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1)
    (h : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + 3 → img x = sideTbImg (portWordAt (𝑊) a).length pI sI t o x) :
    PieceImg (𝑊) passes cT img (Cat.transB ws a M) o
      ((List.range (portWordAt (𝑊) a).length).map (pI t) ++ [sI (t + 1)])
      ([sI t] ++ (List.range (portWordAt (𝑊) a).length).map (pI t)) := by
  obtain ⟨hs, ht⟩ := hok
  unfold PlusCatalogue.transB at hp ⊢
  generalize hn : (portWordAt (𝑊) a).length = n at h hs ht ⊢
  generalize Cat.transAddr ws a.1 a.2 (M, false) true = A at hp hs ⊢
  generalize Cat.transAddr ws a.1 a.2 (Cat.trW (portWordAt (𝑊) a) M, false) false = B at hp ht ⊢
  have hcross : ∀ j, passes Cat.transLabel (A, false) (B, false) j → j < (portWordAt (𝑊) (B, false)).length →
      img (o, tableCont (𝑊) (A, false) (portWordAt (𝑊) (A, false)).length j) =
      img (o, (portWordAt (𝑊) (A, false)).length + j) := by
    intro j hj hjt
    obtain ⟨hj0, hc⟩ := hpass _ _ _ j hj
    rw [hc, hs]
    rw [ht] at hjt
    rw [h _ le_rfl (by simp), h _ le_rfl (by simp), sideTbImg_src (by omega),
      show n + 1 + j = n + 2 + (j - 1) by omega, sideTbImg_tgt]
  have h1 := PieceImg.table (img := img) hp.compL hcross
  have e1 : (List.range (portWordAt (𝑊) (A, false)).length).map (fun u => img (o, u)) =
      (List.range n).map (pI t) ++ [sI (t + 1)] := by
    rw [hs, List.range_succ, List.map_append, List.map_singleton, h (o, n) le_rfl (by simp), sideTbImg_in]
    congr 1
    exact range_map_congr fun u hu => by rw [h (o, u) le_rfl (by simp), sideTbImg_src hu]
  have e2 : (List.range (portWordAt (𝑊) (B, false)).length).map
      (fun j => img (o, (portWordAt (𝑊) (A, false)).length + j)) = [sI t] ++ (List.range n).map (pI t) := by
    rw [ht, hs, List.range_succ_eq_map, List.map_cons, List.map_map, h (o, n + 1 + 0) le_rfl (by simp),
      show n + 1 + 0 = n + 1 by rfl, sideTbImg_out, List.singleton_append]
    congr 1
    exact range_map_congr fun u _ => by
      simp only [Function.comp_apply]
      rw [h (o, n + 1 + (u + 1)) le_rfl (by simp), show n + 1 + (u + 1) = n + 2 + u by omega, sideTbImg_tgt]
  have e3 : ∀ b, img (o + leafCount (CExpr.table Cat.transLabel (A, false) (B, false) : CExpr P.R.signature), b) = sI t := fun b => by
    rw [h (o + leafCount (CExpr.table Cat.transLabel (A, false) (B, false) : CExpr P.R.signature), b) (by simp [leafCount])
      (by simp [leafCount])]
    simp only [leafCount, sideTbImg_read]
  have h2 := PieceImg.read (ws := 𝑊) (passes := passes) (img := img) hp.compR.tens_l (by rw [e3 1, e3 0])
  have h3 := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hp.compR.tens_r
  have e5 : (List.range (portWordAt (𝑊) a).length).map (fun u => img (o + leafCount (CExpr.table Cat.transLabel
      (A, false) (B, false) : CExpr P.R.signature) + leafCount (CExpr.read (P.X.letterOf (Cat.trW (portWordAt (𝑊) a) M, false)) : CExpr P.R.signature), u)) =
      (List.range n).map (pI t) := by
    rw [hn]
    exact range_map_congr fun u _ => by
      rw [h (o + leafCount (CExpr.table Cat.transLabel (A, false) (B, false) : CExpr P.R.signature) +
        leafCount (CExpr.read (P.X.letterOf (Cat.trW (portWordAt (𝑊) a) M, false)) : CExpr P.R.signature), u)
        (by simp only [leafCount]; omega) (by simp only [leafCount]; omega)]
      simp only [leafCount, show o + 1 + 1 = o + 2 by rfl, sideTbImg_id]
  rw [e3 0, e3 1] at h2
  rw [e5] at h3
  rw [e1, e2] at h1
  exact h1.comp (h2.tensor h3)

theorem sidePortW_cons (t : ℕ) (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
    sidePortW Cat ws pI t (p :: ps) = (List.range (portWordAt (𝑊) p).length).map (pI t) ++ sidePortW Cat ws pI (t + 1) ps :=
  rfl

/-- **The transport past a list of ports**: from the port letters and the segment `t + |D|` (the current entering) to
the segment `t` (the current after all the ports) and the port letters. -/
theorem PieceImg.transF (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1) :
    ∀ (D : List (ℕ × Bool)) (M t o : ℕ) {i vb : ℕ}, PosAt cT (Cat.transF ws D M) o i vb → SideTFOk Cat ws D M →
    (∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + sideTfLeaves D → img x = sideTfImg Cat ws pI sI D t o x) →
    PieceImg (𝑊) passes cT img (Cat.transF ws D M) o (sidePortW Cat ws pI t D ++ [sI (t + D.length)])
      ([sI t] ++ sidePortW Cat ws pI t D)
  | [], M, t, o, _, _, hp, hok, h => by
      have h1 := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hp
      have e : (List.range (portWordAt (𝑊) (Cat.leafAddr ws (M, false), false)).length).map (fun u => img (o, u)) =
          [sI t] := by
        rw [show (portWordAt (𝑊) (Cat.leafAddr ws (M, false), false)).length = 1 from hok]
        simp [h (o, 0) le_rfl (by simp [sideTfLeaves]), sideTfImg]
      rw [e] at h1
      exact h1
  | [a], M, t, o, _, _, hp, hok, h => by
      have h1 := PieceImg.transB Cat (passes := passes) (img := img) (pI := pI) (sI := sI) a M t o hp hok hpass (fun x h1 h2 => by
        rw [h x h1 (by simpa [sideTfLeaves] using h2)]; rfl)
      simpa [sidePortW, PlusCatalogue.transF] using h1
  | a :: b :: L, M, t, o, _, _, hp, hok, h => by
      obtain ⟨hokB, hokF⟩ := hok
      change PosAt cT (.comp (.tensor (.identity a) (Cat.transF ws (b :: L) M))
        (.tensor (Cat.transB ws a (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L)))) o _ _ at hp
      change PieceImg (𝑊) passes cT img (.comp (.tensor (.identity a) (Cat.transF ws (b :: L) M))
        (.tensor (Cat.transB ws a (Cat.trF ws (b :: L) M)) (Cat.idPorts ws (b :: L)))) o _ _
      have hlt : sideTfLeaves (a :: b :: L) = 1 + sideTfLeaves (b :: L) + 3 + (b :: L).length := rfl
      have hI := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hp.compL.tens_l
      have eI : (List.range (portWordAt (𝑊) a).length).map (fun u => img (o, u)) =
          (List.range (portWordAt (𝑊) a).length).map (pI t) :=
        range_map_congr fun u _ => by
          rw [h (o, u) le_rfl (by rw [hlt]; show o < _; omega)] <;> simp [sideTfImg]
      rw [eI] at hI
      have hF := PieceImg.transF hpass (b :: L) M (t + 1) (o + 1) hp.compL.tens_r hokF (fun x h1 h2 => by
        rw [h x (by omega) (by rw [hlt]; omega)]
        simp only [sideTfImg]
        rw [if_neg (by omega), if_pos (by omega)])
      have hA := PieceImg.tensor hI hF
      have ho : o + leafCount (CExpr.tensor (.identity a) (Cat.transF ws (b :: L) M) : CExpr P.R.signature) =
          o + 1 + sideTfLeaves (b :: L) := by
        simp only [leafCount, leafCount_transF]; omega
      have hpB := hp.compR.tens_l
      rw [ho] at hpB
      have hB := PieceImg.transB Cat (passes := passes) (img := img) (pI := pI) (sI := sI) a (Cat.trF ws (b :: L) M) t (o + 1 + sideTfLeaves (b :: L)) hpB hokB hpass
        (fun x h1 h2 => by
          rw [h x (by omega) (by rw [hlt]; omega)]
          simp only [sideTfImg]
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])
      have hpP := hp.compR.tens_r
      rw [ho] at hpP
      have hP := PieceImg.idPorts Cat (passes := passes) (img := img) (pI := pI) (b :: L) (t + 1)
        (o + 1 + sideTfLeaves (b :: L) + leafCount (Cat.transB ws a (Cat.trF ws (b :: L) M))) hpP
        (fun x h1 h2 => by
          have h3 : leafCount (Cat.transB ws a (Cat.trF ws (b :: L) M)) = 3 := rfl
          rw [h3] at h1 h2
          rw [sideLc_idPorts_cons] at h2
          rw [h x (by omega) (by rw [hlt]; omega)]
          simp only [sideTfImg]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          simp only [sideIdImg]; congr 2; omega)
      have hBP := PieceImg.tensor hB hP
      rw [← ho] at hBP
      have hA' := hA.congr rfl (show _ = ((List.range (portWordAt (𝑊) a).length).map (pI t) ++ [sI (t + 1)]) ++
        sidePortW Cat ws pI (t + 1) (b :: L) by simp)
      refine (hA'.comp hBP).congr ?_ ?_
      · rw [sidePortW_cons Cat t a (b :: L), List.append_assoc,
          show t + 1 + (b :: L).length = t + (a :: b :: L).length by simp only [List.length_cons]; omega]
      · rw [sidePortW_cons Cat t a (b :: L), List.append_assoc]

/-! ## A side written as the transport with its current legs bent -/

variable (ws) in
/-- **A side written as the transport past the ports `D` with its current legs bent** (the branch of
`PlusCatalogue.sideCore` at the wire of a dual current `(N, true)`, with `M` the current entering the transport). -/
def sideTE (D : List (ℕ × Bool)) (N M : ℕ) : CExpr P.R.signature :=
  .comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
      (.tensor (Cat.idPorts ws D) (.cup (Cat.leafAddr ws (M, false), false))))
    (.comp (.tensor (.identity (Cat.leafAddr ws (N, true), false))
        (.tensor (Cat.transF ws D M) (.identity (Cat.leafAddr ws (M, true), false))))
      (.tensor (.cap (Cat.leafAddr ws (N, false), false))
        (.tensor (Cat.idPorts ws D) (.identity (Cat.leafAddr ws (M, true), false)))))

/-- **The images at a side written as a transport** at the leaf `o`: the source of the side and the current leaving
the transport are the segment `0`, the cup, the current entering the transport and the target the segment `|D|`. -/
def sideImgT {α : Type} (pI : ℕ → ℕ → α) (sI : ℕ → α) (D : List (ℕ × Bool)) (o : ℕ) (x : ℕ × ℕ) : α :=
  if x.1 = o then sI 0
  else if x.1 < o + 1 + D.length then sideIdImg pI 0 (o + 1) x
  else if x.1 = o + 1 + D.length then sI D.length
  else if x.1 = o + (D.length + 2) then sI 0
  else if x.1 < o + (D.length + 2) + 1 + sideTfLeaves D then sideTfImg Cat ws pI sI D 0 (o + (D.length + 2) + 1) x
  else if x.1 = o + (D.length + 2) + 1 + sideTfLeaves D then sI D.length
  else if x.1 = o + (D.length + 2) + (sideTfLeaves D + 2) then sI 0
  else if x.1 < o + (D.length + 2) + (sideTfLeaves D + 2) + 1 + D.length then
    sideIdImg pI 0 (o + (D.length + 2) + (sideTfLeaves D + 2) + 1) x
  else sI D.length

theorem lc_identity (w : ℕ × Bool) : leafCount (CExpr.identity w : CExpr P.R.signature) = 1 := rfl
theorem lc_cup (w : ℕ × Bool) : leafCount (CExpr.cup w : CExpr P.R.signature) = 1 := rfl
theorem lc_cap (w : ℕ × Bool) : leafCount (CExpr.cap w : CExpr P.R.signature) = 1 := rfl
theorem lc_tensor (f g : CExpr P.R.signature) : leafCount (CExpr.tensor f g) = leafCount f + leafCount g := rfl
theorem lc_comp (f g : CExpr P.R.signature) : leafCount (CExpr.comp f g) = leafCount f + leafCount g := rfl

theorem single_img {n o : ℕ} {v : ℕ × ℕ} (hn : n = 1) (hv : img (o, 0) = v) :
    (List.range n).map (fun u => img (o, u)) = [v] := by
  subst hn; simp [hv]

theorem leafCount_idPorts_ne {D : List (ℕ × Bool)} (hD : D ≠ []) : leafCount (Cat.idPorts ws D) = D.length := by
  cases D with
  | nil => exact absurd rfl hD
  | cons p ps => exact sideLc_idPorts_cons Cat ws p ps

theorem leafCount_sideTE {D : List (ℕ × Bool)} (hD : D ≠ []) (N M : ℕ) :
    leafCount (sideTE Cat ws D N M) = (D.length + 2) + (sideTfLeaves D + 2) + (D.length + 2) := by
  simp only [sideTE, leafCount, leafCount_idPorts_ne Cat hD, leafCount_transF]; omega

theorem occFree_sideTE (D : List (ℕ × Bool)) (N M : ℕ) : OccFree (sideTE Cat ws D N M) = true := by
  simp [sideTE, OccFree, occFree_idPorts Cat ws, occFree_transF Cat ws]

/-- Evaluation of `sideImgT` at a letter of a known leaf. -/
local macro "rs_eval" : tactic =>
  `(tactic| (simp only [sideImgT]; split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)))

set_option maxHeartbeats 1000000 in
/-- **A side written as the transport with its current legs bent**: from the segment `0` and the port letters to the
port letters and the segment `|D|`. -/
theorem PieceImg.sideT (hpass : ∀ l s t' j, passes l s t' j → 0 < j ∧ tableCont (𝑊) s (portWordAt (𝑊) s).length j = j - 1)
    {D : List (ℕ × Bool)} (hD : D ≠ []) (N M o : ℕ) {i vb : ℕ} (hp : PosAt cT (sideTE Cat ws D N M) o i vb)
    (hNt : (portWordAt (𝑊) (Cat.leafAddr ws (N, true), false)).length = 1)
    (hNf : (portWordAt (𝑊) (Cat.leafAddr ws (N, false), false)).length = 1)
    (hMf : (portWordAt (𝑊) (Cat.leafAddr ws (M, false), false)).length = 1)
    (hMt : (portWordAt (𝑊) (Cat.leafAddr ws (M, true), false)).length = 1)
    (hok : SideTFOk Cat ws D M)
    (h : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + leafCount (sideTE Cat ws D N M) → img x = sideImgT Cat (ws := ws) pI sI D o x) :
    PieceImg (𝑊) passes cT img (sideTE Cat ws D N M) o ([sI 0] ++ sidePortW Cat ws pI 0 D)
      (sidePortW Cat ws pI 0 D ++ [sI D.length]) := by
  have hlD := leafCount_idPorts_ne Cat (ws := ws) hD
  have hlS := leafCount_sideTE Cat (ws := ws) hD N M
  have hT := leafCount_transF Cat ws D M
  set n := D.length with hn
  set tf := sideTfLeaves D with htf
  unfold sideTE at hp
  unfold sideTE
  -- the agreement of `img` with a piece, read off `sideImgT`
  have hh : ∀ x : ℕ × ℕ, o ≤ x.1 → x.1 < o + (n + 2) + (tf + 2) + (n + 2) → img x = sideImgT Cat (ws := ws) pI sI D o x :=
    fun x h1 h2 => h x h1 (by rw [hlS]; omega)
  have hv : ∀ u : ℕ, o ≤ u → u < o + (n + 2) + (tf + 2) + (n + 2) → img (u, 0) = sideImgT Cat (ws := ws) pI sI D o (u, 0) :=
    fun u h1 h2 => hh (u, 0) h1 h2
  -- layer 1
  have hp1 : PosAt cT _ o _ _ := hp.compL.tens_l
  have hp2 : PosAt cT (Cat.idPorts ws D) (o + 1) _ _ := hp.compL.tens_r.tens_l.of_eq rfl
  have hp3 : PosAt cT (.cup (Cat.leafAddr ws (M, false), false)) (o + 1 + n) _ _ :=
    hp.compL.tens_r.tens_r.of_eq (by simp only [lc_identity, hlD])
  have p1 := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hp1
  rw [single_img (v := sI 0) hNt (by rw [hv o le_rfl (by omega)] <;> rs_eval)] at p1
  have p2 := PieceImg.idPorts Cat (passes := passes) (img := img) (pI := pI) D 0 (o + 1) hp2
    (fun x h1 h2 => by rw [hlD] at h2; rw [hh x (by omega) (by omega)] <;> rs_eval)
  have p3 := PieceImg.cup (ws := 𝑊) (passes := passes) (img := img) hp3
  rw [single_img (v := sI n) hMf (by rw [hv _ (by omega) (by omega)] <;> rs_eval)] at p3
  have L1 := p1.tensor_at (p2.tensor_at p3 (by rw [hlD])) rfl
  -- layer 2
  have hq1 : PosAt cT (.identity (Cat.leafAddr ws (N, true), false)) (o + (n + 2)) _ _ :=
    hp.compR.compL.tens_l.of_eq (by simp only [lc_identity, lc_cup, lc_tensor, hlD]; omega)
  have hq2 : PosAt cT (Cat.transF ws D M) (o + (n + 2) + 1) _ _ :=
    hp.compR.compL.tens_r.tens_l.of_eq (by simp only [lc_identity, lc_cup, lc_tensor, hlD]; omega)
  have hq3 : PosAt cT (.identity (Cat.leafAddr ws (M, true), false)) (o + (n + 2) + 1 + tf) _ _ :=
    hp.compR.compL.tens_r.tens_r.of_eq (by simp only [lc_identity, lc_cup, lc_tensor, hlD, hT]; omega)
  have q1 := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hq1
  rw [single_img (v := sI 0) hNt (by rw [hv _ (by omega) (by omega)] <;> rs_eval)] at q1
  have q2 := PieceImg.transF Cat (passes := passes) (img := img) (pI := pI) (sI := sI) hpass D M 0 _ hq2 hok
    (fun x h1 h2 => by rw [hh x (by omega) (by omega)] <;> rs_eval)
  have q3 := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hq3
  rw [single_img (v := sI n) hMt (by rw [hv _ (by omega) (by omega)] <;> rs_eval)] at q3
  have L2 := q1.tensor_at (q2.tensor_at q3 (by rw [hT])) rfl
  -- layer 3
  have hr1 : PosAt cT (.cap (Cat.leafAddr ws (N, false), false)) (o + (n + 2) + (tf + 2)) _ _ :=
    hp.compR.compR.tens_l.of_eq (by simp only [lc_identity, lc_cup, lc_tensor, hlD, hT]; omega)
  have hr2 : PosAt cT (Cat.idPorts ws D) (o + (n + 2) + (tf + 2) + 1) _ _ :=
    hp.compR.compR.tens_r.tens_l.of_eq (by simp only [lc_identity, lc_cup, lc_cap, lc_tensor, hlD, hT]; omega)
  have hr3 : PosAt cT (.identity (Cat.leafAddr ws (M, true), false)) (o + (n + 2) + (tf + 2) + 1 + n) _ _ :=
    hp.compR.compR.tens_r.tens_r.of_eq (by simp only [lc_identity, lc_cup, lc_cap, lc_tensor, hlD, hT]; omega)
  have r1 := PieceImg.cap (ws := 𝑊) (passes := passes) (img := img) hr1
  rw [single_img (v := sI 0) hNf (by rw [hv _ (by omega) (by omega)] <;> rs_eval)] at r1
  have r2 := PieceImg.idPorts Cat (passes := passes) (img := img) (pI := pI) D 0 _ hr2
    (fun x h1 h2 => by rw [hlD] at h2; rw [hh x (by omega) (by omega)] <;> rs_eval)
  have r3 := PieceImg.identity (ws := 𝑊) (passes := passes) (img := img) hr3
  rw [single_img (v := sI n) hMt (by rw [hv _ (by omega) (by omega)] <;> rs_eval)] at r3
  have L3 := r1.tensor_at (r2.tensor_at r3 (by rw [hlD])) rfl
  have L23 := (L2.congr rfl (show _ = [sI 0, sI 0] ++ sidePortW Cat ws pI 0 D ++ [sI n] by simp)).comp_at
    (L3.congr (show _ = [sI 0, sI 0] ++ sidePortW Cat ws pI 0 D ++ [sI n] by simp) rfl)
    (by simp only [lc_identity, lc_tensor, hT]; omega)
  exact ((L1.congr rfl (show _ = [sI 0] ++ (sidePortW Cat ws pI 0 D ++ [sI (0 + n)] ++ [sI n]) by simp)).comp_at
    (L23.congr rfl rfl) (by simp only [lc_identity, lc_cup, lc_tensor, hlD]; omega)).congr (by simp) (by simp)

end SymPlGH.Paper.Section14Record
