import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_25582

namespace PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev BitFn (n : Nat) := (Fin n → Bool) → Bool

structure Bank (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ReadsBack n ⟨gates,0⟩

namespace Bank
variable {n : Nat}

def val (B : Bank n) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).getD i false

def Has (B : Bank n) (f : BitFn n) : Prop :=
  ∃ i < n + B.gates.length, ∀ x, B.val i x = f x

def Ext (B D : Bank n) : Prop := ∀ {f}, B.Has f → D.Has f

def Grow (B : Bank n) (cost : Nat) (p : Bank n → Prop) : Prop :=
  ∃ D, B.Ext D ∧ D.gates.length ≤ B.gates.length + cost ∧ p D

def empty (n : Nat) : Bank n := ⟨[],by simp [FanInTwo],by simp [ReadsBack]⟩

lemma input (i : Fin n) : (empty n).Has (fun x => x i) := by
  refine ⟨i,i.isLt,?_⟩
  intro x
  simp [val,empty,Circuit.wires,List.getD_eq_getElem?_getD,i.isLt]

lemma Grow.pure (B : Bank n) {p : Bank n → Prop} (h : p B) : B.Grow 0 p :=
  ⟨B,fun h => h,by omega,h⟩

lemma Grow.weaken {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (hab : a ≤ b) (hpq : ∀ D, p D → q D) : B.Grow b q := by
  obtain ⟨D,e,c,t⟩ := h
  exact ⟨D,e,by omega,hpq D t⟩

lemma Grow.bind {B : Bank n} {p q : Bank n → Prop} {a b : Nat} (h : B.Grow a p)
    (f : ∀ D, B.Ext D → p D → D.Grow b q) : B.Grow (a+b) q := by
  obtain ⟨D,e,c,t⟩ := h
  obtain ⟨E,e',c',t'⟩ := f D e t
  exact ⟨E,fun h => e' (e h),by omega,t'⟩

private lemma wireLen (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma gate (B : Bank n) (g : Gate)
    (ok : g.op ∈ ({GateOp.and, .or, .not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (back : ∀ i ∈ g.inputs, i < n+B.gates.length) :
    B.Grow 1 (fun D => D.Has (fun x => g.op.eval (g.inputs.map fun i => B.val i x))) := by
  let D : Bank n :=
    { gates := B.gates ++ [g]
      fan := by
        intro g' h
        change g' ∈ B.gates ++ [g] at h
        rcases List.mem_append.mp h with h|h
        · exact B.fan g' h
        · simpa using (show g' = g from List.mem_singleton.mp h) ▸ ok
      back := by
        intro j hj w hw
        change j < (B.gates ++ [g]).length at hj
        change w ∈ ((B.gates ++ [g]).getD j _).inputs at hw
        by_cases h : j < B.gates.length
        · rw [List.getD_append _ _ _ _ h] at hw
          exact B.back j h w hw
        · have he : j = B.gates.length := by simp at hj; omega
          subst j
          simp at hw
          exact back w hw }
  have hv (x : Fin n → Bool) :
      ((⟨D.gates,0⟩ : Circuit).wires (List.ofFn x)) =
        ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)) ++
        [g.op.eval (g.inputs.map fun i => B.val i x)] := by
    simp [D,val,Circuit.wires,List.foldl_append]
  have hl (x : Fin n → Bool) :
      ((⟨B.gates,0⟩ : Circuit).wires (List.ofFn x)).length = n+B.gates.length := by
    simp [wireLen]
  refine ⟨D,?_,by simp [D],n+B.gates.length,by simp [D],?_⟩
  · intro f hf
    obtain ⟨i,hi,he⟩ := hf
    refine ⟨i,by simp [D]; omega,?_⟩
    intro x
    unfold val
    rw [hv,List.getD_append _ _ _ _ (by rw [hl]; exact hi)]
    exact he x
  · intro x
    unfold val
    rw [hv,← hl x]
    simp [val,List.getD_eq_getElem?_getD]

lemma const (B : Bank n) (b : Bool) : B.Grow 1 (fun D => D.Has (fun _ => b)) := by
  cases b with
  | false => simpa [GateOp.eval] using B.gate ⟨.or,[]⟩ (by simp) (by simp)
  | true => simpa [GateOp.eval] using B.gate ⟨.and,[]⟩ (by simp) (by simp)

lemma inv {B : Bank n} {f : BitFn n} (a : B.Has f) :
    B.Grow 1 (fun D => D.Has (fun x => !(f x))) := by
  obtain ⟨i,hi,he⟩ := a
  simpa [GateOp.eval,he] using B.gate ⟨.not,[i]⟩ (by simp) (by simpa using hi)

lemma meet {B : Bank n} {f g : BitFn n} (a : B.Has f) (b : B.Has g) :
    B.Grow 1 (fun D => D.Has (fun x => f x && g x)) := by
  obtain ⟨i,hi,he⟩ := a
  obtain ⟨j,hj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.and,[i,j]⟩ (by simp) (by simp [hi,hj])

lemma join {B : Bank n} {f g : BitFn n} (a : B.Has f) (b : B.Has g) :
    B.Grow 1 (fun D => D.Has (fun x => f x || g x)) := by
  obtain ⟨i,hi,he⟩ := a
  obtain ⟨j,hj,hf⟩ := b
  simpa [GateOp.eval,he,hf] using B.gate ⟨.or,[i,j]⟩ (by simp) (by simp [hi,hj])

lemma xor2 {B : Bank n} {f g : BitFn n} (a : B.Has f) (b : B.Has g) :
    B.Grow 4 (fun D => D.Has (fun x => xor (f x) (g x))) := by
  apply (meet a b).bind (b := 3)
  intro C e hab
  apply (inv hab).bind (b := 2)
  intro D e' hn
  apply (join (e' (e a)) (e' (e b))).bind (b := 1)
  intro E e'' hor
  apply (meet hor (e'' hn)).weaken (le_refl _)
  intro F h
  have eq (x) : ((f x || g x) && !(f x && g x)) = xor (f x) (g x) := by
    cases f x <;> cases g x <;> decide
  simpa only [eq] using h

lemma collect {α : Type} (B : Bank n) (l : List α) (f : α → BitFn n) (cost : Nat)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (fun E => E.Has (f i))) :
    B.Grow (l.length*cost) (fun D => ∀ i ∈ l, D.Has (f i)) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), D.Has (f i)) (by simp))
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost) (q:=fun E => ∀ i ∈ a::l, E.Has (f i)) (by
      intro D e haveL
      obtain ⟨E,e',c',ha⟩ := emit D e a (by simp)
      refine ⟨E,e',c',?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact ha
      · exact e' (haveL i h))
    simpa [Nat.succ_mul] using out

lemma collectFin (B : Bank n) (m : Nat) (f : Fin m → BitFn n) (cost : Nat)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow cost (fun E => E.Has (f i))) :
    B.Grow (m*cost) (fun D => ∀ i, D.Has (f i)) := by
  simpa using B.collect (List.finRange m) f cost (fun D e i _ => emit D e i)

lemma finish {f : BitFn n} {b : Nat} (h : (empty n).Grow b (fun B => B.Has f)) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack n C ∧ C.size ≤ b ∧
      ∀ bits, C.eval (List.ofFn bits) = f bits := by
  obtain ⟨B,_,budget,i,_,he⟩ := h
  exact ⟨⟨B.gates,i⟩, B.fan, B.back, by simpa [Circuit.size, empty] using budget, he⟩

end Bank
end PEqualNP.Outside.L_meta_25586_aux.Builder

namespace PEqualNP.Outside.L_meta_25586_aux.Builder.Bank

variable {n : Nat}

lemma xorConst {B : Bank n} {f : BitFn n} (a : B.Has f) (b : Bool) :
    B.Grow 1 (fun D => D.Has (fun x => xor (f x) b)) := by
  cases b with
  | false =>
    have h := Grow.pure B (p:=fun D => D.Has f) a
    simpa using h.weaken (b:=1) (q:=fun D => D.Has f) (by decide) (fun _ t => t)
  | true => simpa using inv a

private def foldOp (all : Bool) (a b : Bool) : Bool := if all then a && b else a || b

private lemma emitFoldOp {B : Bank n} (all : Bool) {f g : BitFn n}
    (a : B.Has f) (b : B.Has g) :
    B.Grow 1 (fun D => D.Has (fun x => foldOp all (f x) (g x))) := by
  cases all with
  | true => exact meet a b
  | false => exact join a b

private lemma foldSlots {α : Type} (all : Bool) (B : Bank n) (l : List α)
    (f : α → BitFn n) (cost : Nat)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (fun E => E.Has (f i))) :
    B.Grow (1+l.length*(cost+1)) (fun D => D.Has (fun x =>
      if all then l.all (fun i => f i x) else l.any (fun i => f i x))) := by
  induction l with
  | nil =>
    simpa using B.const all
  | cons a l ih =>
    have t := ih (fun D e i hi => emit D e i (by simp [hi]))
    have out := t.bind (b:=cost+1)
      (q:=fun E => E.Has (fun x => if all then (a::l).all (fun i => f i x)
        else (a::l).any (fun i => f i x))) (by
      intro D e acc
      apply (emit D e a (by simp)).bind (b:=1)
      intro E e' ha
      have computed := emitFoldOp all ha (e' acc)
      cases all <;> simpa [foldOp] using computed)
    simpa [Nat.succ_mul,Nat.add_assoc] using out

lemma anySlots {α : Type} (B : Bank n) (l : List α) (f : α → BitFn n) (cost : Nat)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow cost (fun E => E.Has (f i))) :
    B.Grow (1+l.length*(cost+1))
      (fun D => D.Has (fun x => l.any (fun i => f i x))) :=
  foldSlots false B l f cost emit

lemma anyBits {α : Type} {B : Bank n} (l : List α) (f : α → BitFn n)
    (h : ∀ i ∈ l, B.Has (f i)) :
    B.Grow (1+l.length) (fun D => D.Has (fun x => l.any (fun i => f i x))) := by
  simpa using anySlots B l f 0 (fun D e i hi => Grow.pure D (e (h i hi)))

end PEqualNP.Outside.L_meta_25586_aux.Builder.Bank

namespace PEqualNP.Outside.L_meta_25586_aux
def chi (a b c : Bool) := xor a (!b && c)
def rot (k s w : Nat) := ((w <<< (s%k)) ||| (w >>> (k-s%k))) % 2^k
def flipAt (f : Nat → Bool) (i : Nat) := (f i).toNat <<< i
lemma flipBit (f : Nat → Bool) (i j : Nat) :
    (flipAt f i).testBit j = (if j=i then f i else false) := by
  unfold flipAt; rw [Nat.testBit_shiftLeft,Nat.testBit_bool_toNat]
  rcases lt_trichotomy j i with hl|he|hg
  · simp [Nat.not_le.mpr hl,Nat.ne_of_lt hl]
  · simp [he]
  · simp [Nat.le_of_lt hg,show j-i≠0 by omega,Nat.ne_of_gt hg]
lemma packBit (f : Nat → Bool) (l : List Nat) (acc j : Nat) :
  (l.foldl (fun z i => z ||| flipAt f i) acc).testBit j =
    (acc.testBit j || (decide (j∈l) && f j)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,flipBit]
    by_cases h : j=x
    · subst x; cases e : f j <;> simp [e,Bool.or_assoc]
    · simp [h]
def rawStep (k w : Nat) := (List.range k).foldl (fun z i =>
    z ||| flipAt (fun j => chi (w.testBit j) (w.testBit ((j+1)%k)) (w.testBit ((j+2)%k))) i) 0
lemma stepBit {k j} (h : j<k) (w : Nat) :
    (rawStep k w).testBit j = chi (w.testBit j) (w.testBit ((j+1)%k)) (w.testBit ((j+2)%k)) := by
  simp [rawStep,packBit,h]
lemma rotBit {k j s w : Nat} (h : j<k) (hs : s<k) (hw : w<2^k) :
    (rot k s w).testBit j = w.testBit (if j<s then k-s+j else j-s) := by
  simp only [rot,Nat.mod_eq_of_lt hs,Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and,
    Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases hj : j<s
  · simp [hj,Nat.not_le.mpr hj]
  · have big : w.testBit (k-s+j) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj,Nat.le_of_not_gt hj,big]
end PEqualNP.Outside.L_meta_25586_aux

namespace PEqualNP.Outside.L_meta_25586_aux
def idx (k : Nat) (j : Int) := (j % (k : Int)).toNat
def bits (k w : Nat) (j : Int) := w.testBit (idx k j)
lemma idxlt {k : Nat} (kp : 0 < k) (j : Int) : idx k j < k := by
  have h := Int.emod_lt_of_pos j (show (0:Int)<k by omega)
  unfold idx;omega
lemma idxSub {k s : Nat} (hs : s<k) (j : Int) :
    idx k (j-(s:Int)) = if idx k j<s then k-s+idx k j else idx k j-s := by
  have hp : (0:Int)<k := by omega
  have a := Int.emod_nonneg j (ne_of_gt hp)
  have b := Int.emod_lt_of_pos j hp
  unfold idx; rw [← Int.emod_sub_emod j (k:Int) (s:Int)]; split
  · next h =>
    rw [←Int.add_emod_left,Int.emod_eq_of_lt (by omega) (by omega)];omega
  · next h => rw [Int.emod_eq_of_lt (by omega) (by omega)];omega
lemma bitsRot {k s w : Nat} (hs : s<k) (hw : w<2^k) (j : Int) :
    bits k (rot k s w) j = bits k w (j-(s:Int)) := by
  unfold bits;rw [rotBit (idxlt (by omega) _) hs hw,idxSub hs]
lemma idxAdd {k : Nat} (kp : 0<k) (j : Int) (s : Nat) :
    (idx k j+s)%k = idx k (j+(s:Int)) := by
  have a := Int.emod_nonneg j (show (k:Int)≠0 by omega)
  unfold idx
  rw [←Int.emod_add_emod j (k:Int) (s:Int)]
  have eq : (j%(k:Int)+(s:Int)).toNat = (j%(k:Int)).toNat + s := by omega
  rw [@Int.toNat_emod (j%(k:Int)+(s:Int)) (k:Int) (by omega) (by omega),eq]
  rfl
lemma bitsStep {k : Nat} (kp : 0<k) (w : Nat) (j : Int) :
    bits k (rawStep k w) j = chi (bits k w j) (bits k w (j+1)) (bits k w (j+2)) := by
  unfold bits; rw [stepBit (idxlt kp _), idxAdd kp j 1,idxAdd kp j 2]; rfl
lemma bitsXor (k a b : Nat) (j : Int) : bits k (a ^^^ b) j = xor (bits k a j) (bits k b j) := Nat.testBit_xor ..
lemma stepBound (k w : Nat) : rawStep k w < 2^k := by
  have e : rawStep k w % 2^k = rawStep k w := by
    apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i<k
    · simp [Nat.testBit_mod_two_pow,h]
    · simp [Nat.testBit_mod_two_pow,rawStep,packBit,h]
  rw [←e];exact Nat.mod_lt _ (by positivity)
end PEqualNP.Outside.L_meta_25586_aux

namespace PEqualNP.Outside.L_meta_25586_aux
namespace Eval
open Builder Builder.Bank
variable {n k : Nat}

abbrev Word (n : Nat) := (Fin n → Bool) → Nat
def HasWord (k : Nat) (B : Bank n) (W : Word n) : Prop :=
  ∀ j : Int, B.Has (fun x => bits k (W x) j)

lemma idxNat {i : Nat} (h : i<k) : idx k (i : Int) = i := by
  unfold idx
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

lemma wordLift {B D : Bank n} {W : Word n} (ext : B.Ext D) (h : HasWord k B W) :
    HasWord k D W := fun j => ext (h j)

lemma fromFin {B : Bank n} {W : Word n} (hk : 0<k)
    (h : ∀ i : Fin k, B.Has (fun x => (W x).testBit i.val)) : HasWord k B W :=
  fun j => h ⟨idx k j,idxlt hk j⟩

lemma wordBuild {B : Bank n} {W : Word n} (hk : 0<k) (c : Nat)
    (h : ∀ D : Bank n, B.Ext D → ∀ j:Int, D.Grow c (fun E => E.Has (fun x => bits k (W x) j))) :
    B.Grow (k*c) (fun D => HasWord k D W) := by
  apply (B.collectFin k (fun i x => (W x).testBit i.val) c ?_).weaken (le_refl _)
  · intro D hD; exact fromFin hk hD
  · intro D e i; simpa only [bits,idxNat i.isLt] using h D e i.val

lemma rotated {B : Bank n} {W : Word n} {s : Nat} (h : HasWord k B W) (hs : s<k)
    (hw : ∀x,W x<2^k) : HasWord k B (fun x => rot k s (W x)) := by
  intro j; simpa only [bitsRot hs (hw _)] using h (j-s)

lemma xorWords {B : Bank n} {W V : Word n} (hk : 0<k) (h : HasWord k B W) (v : HasWord k B V) :
    B.Grow (k*4) (fun D => HasWord k D (fun x => W x ^^^ V x)) := by
  apply wordBuild hk
  intro D e j
  simpa only [bitsXor] using xor2 (e (h j)) (e (v j))

lemma chiBit {B : Bank n} {a b c : BitFn n} (ha:B.Has a) (hb:B.Has b) (hc:B.Has c) :
    B.Grow 6 (fun D => D.Has (fun x => chi (a x) (b x) (c x))) := by
  apply (inv hb).bind (b:=5)
  intro D e hnot
  apply (meet hnot (e hc)).bind (b:=4)
  intro E f hh
  exact xor2 (f (e ha)) hh

lemma nonlinear {B : Bank n} {W : Word n} (hk:0<k) (h:HasWord k B W) :
    B.Grow (k*6) (fun D => HasWord k D (fun x => rawStep k (W x))) := by
  apply wordBuild hk
  intro D e j
  simpa only [bitsStep hk] using chiBit (e (h j)) (e (h (j+1))) (e (h (j+2)))

lemma xorConst {B : Bank n} {W : Word n} (hk:0<k) (h:HasWord k B W) (C:Nat) :
    B.Grow (k*1) (fun D => HasWord k D (fun x => W x ^^^ C)) := by
  apply wordBuild hk
  intro D e j
  simpa only [bitsXor] using Bank.xorConst (e (h j)) (bits k C j)

def round (k dist shift C w state : Nat) :=
  rawStep k (state ^^^ rot k dist state ^^^ rot k (k-dist) state) ^^^ rot k shift w ^^^ C

lemma roundBound {k dist shift C w state : Nat} (hC:C<2^k) : round k dist shift C w state<2^k :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (stepBound ..) (Nat.mod_lt _ (by positivity))) hC

end Eval
end PEqualNP.Outside.L_meta_25586_aux

namespace PEqualNP.Outside.L_meta_25586_aux.Eval
open Builder Builder.Bank
variable {n k : Nat}

def highIndices (k low:Nat) := (List.range k).filter (low ≤ ·)
lemma highEq {k low v:Nat} (bv:v<2^k) :
    (!(highIndices k low).any (fun i=>v.testBit i)) = decide (v<2^low) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
  constructor
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases small:i<k
    · simpa using h i (by simp [highIndices,small,hi])
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le bv (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro h i hi
    have hlo:low ≤ i:=by simpa [highIndices] using (List.mem_filter.mp hi).2
    simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hlo))]

lemma testHigh {B:Bank n} {W:Word n} (low:Nat) (h:HasWord k B W) (bw:∀x,W x<2^k) :
    B.Grow (k+2) (fun D=>D.Has (fun x=>decide (W x<2^low))) := by
  have emit (i:Nat) (hi:i∈highIndices k low) : B.Has (fun x=>(W x).testBit i) := by
    have ilt:i<k:=List.mem_range.mp (List.mem_filter.mp hi).1
    simpa only [bits,idxNat ilt] using h i
  obtain ⟨D,e,de,hD⟩:=anyBits (highIndices k low) (fun i x=>(W x).testBit i) emit
  obtain ⟨E,f,ef,v⟩:=inv hD
  have ln:(highIndices k low).length≤k:=by simpa [highIndices] using
    (List.length_filter_le (fun i:Nat=>decide (low ≤ i)) (List.range k))
  refine ⟨E,fun h=>f (e h),by omega,?_⟩
  simpa only [highEq (bw _)] using v

end PEqualNP.Outside.L_meta_25586_aux.Eval

namespace PEqualNP.Outside.L_meta_25586_aux.Guard502

def rowWord (k t w u : Nat) :=
  (List.range t).foldl (fun state j =>
    Eval.round k 1 (2*j) (3^(k+(j+1))%2^k) w state) (rot k 1 w ^^^ u)

def colSteps (k r t w v : Nat) :=
  (List.range t).foldl (fun state j =>
    Eval.round k 2 (3*(j+1)+1) (3^(k+(r+(j+1)))%2^k) w state) (rot k 3 w ^^^ v)

def colWord (k r w v : Nat) := colSteps k r r w v

end PEqualNP.Outside.L_meta_25586_aux.Guard502

namespace PEqualNP.Outside.L_meta_25586_aux.Name
open Builder Builder.Bank PEqualNP.MetaComplexity

theorem nameIndexSucc {n : ℕ} (x : Fin (n + 1) → Bool) :
    tableIndex x = tableIndex (fun i : Fin n => x i.castSucc)
      + (if x (Fin.last n) = true then 2 ^ n else 0) := by
  unfold tableIndex
  rw [Fin.sum_univ_castSucc]
  rfl

theorem nameIndexLt : ∀ {n : ℕ} (x : Fin n → Bool), tableIndex x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [tableIndex]
  | succ n ih =>
    intro x
    rw [nameIndexSucc, pow_succ]
    have := ih (fun i : Fin n => x i.castSucc)
    split <;> omega

theorem nameIndexBit : ∀ {n : ℕ} (x : Fin n → Bool) (i : Fin n),
    Nat.testBit (tableIndex x) i = x i := by
  intro n
  induction n with
  | zero => intro x i; exact i.elim0
  | succ n ih =>
    intro x i
    have hlt := nameIndexLt (fun i : Fin n => x i.castSucc)
    rw [nameIndexSucc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]
    · have hj : (j.castSucc : ℕ) = (j : ℕ) := rfl
      rw [hj]
      by_cases h : x (Fin.last n) = true
      · simp only [h, ↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt]
        exact ih _ j
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero]
        exact ih _ j

def name {k n : Nat} (atWire : Fin k → Fin n) (x : Fin n → Bool) : Nat :=
  (Fin.ofNat (2^k) (tableIndex fun i : Fin k => x (atWire i))).val

lemma nameLt {k n : Nat} (atWire : Fin k → Fin n) (x : Fin n → Bool) :
    name atWire x < 2^k := (Fin.ofNat (2^k) (tableIndex fun i : Fin k => x (atWire i))).isLt

lemma nameBit {k n : Nat} (atWire : Fin k → Fin n) (x : Fin n → Bool) (i : Fin k) :
    (name atWire x).testBit i.val = x (atWire i) := by
  change ((tableIndex fun i : Fin k => x (atWire i)) % 2^k).testBit i.val = _
  rw [Nat.mod_eq_of_lt (nameIndexLt _), nameIndexBit]

lemma nameSig {k n : Nat} (hk : 0<k) (atWire : Fin k → Fin n) (j : Int) :
    (Bank.empty n).Has (fun x => bits k (name atWire x) j) := by
  let i : Fin k := ⟨idx k j,idxlt hk j⟩
  have e (x : Fin n → Bool) : bits k (name atWire x) j = x (atWire i) := nameBit atWire x i
  simpa only [e] using Bank.input (atWire i)

abbrev row (k : Nat) := name (fun i : Fin k => Fin.castAdd k i)
abbrev col (k : Nat) := name (fun i : Fin k => Fin.natAdd k i)

end PEqualNP.Outside.L_meta_25586_aux.Name

namespace PEqualNP.Outside.L_meta_25586_aux
open PEqualNP.Outside.L_meta_25586_aux.Builder
open Bank

private theorem collectSumList {n : Nat} {α : Type} (B : Bank n) (l : List α) (f : α → BitFn n) (cost : α → Nat)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i ∈ l, D.Grow (cost i) (fun E => E.Has (f i))) :
    B.Grow (l.map cost).sum (fun D => ∀ i ∈ l, D.Has (f i)) := by
  induction l with
  | nil => simpa using (Grow.pure B (p:=fun D => ∀ i ∈ ([] : List α), D.Has (f i)) (by simp))
  | cons a l ih =>
    obtain ⟨D,e,c,p⟩ := ih (fun D e i hi => emit D e i (by simp [hi]))
    obtain ⟨E,e',c',v⟩ := emit D e a (by simp)
    refine ⟨E,fun h => e' (e h),by simp;omega,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hin
    · exact v
    · exact e' (p i hin)

theorem collectSum {n m : Nat} (B : Bank n) (f : Fin m → BitFn n) (cost : Fin m → Nat)
    (emit : ∀ D : Bank n, B.Ext D → ∀ i, D.Grow (cost i) (fun E => E.Has (f i))) :
    B.Grow (∑ i, cost i) (fun D => ∀ i, D.Has (f i)) := by
  have h := collectSumList B (List.finRange m) f cost (fun D e i _ => emit D e i)
  have eqn : ((List.finRange m).map cost).sum = ∑ i, cost i := by
    rw [←List.sum_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  simpa [eqn] using h

end PEqualNP.Outside.L_meta_25586_aux

namespace PEqualNP.Outside.L_meta_25586_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.Outside.L_meta_25586_aux.Builder.Bank

private abbrev Good (g : Gate) :=
  g.op ∈ ({GateOp.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private lemma keepOne {n} {B : Bank n} {f : BitFn n} (h : B.Has f) :
    B.Grow 1 (fun D => D.Has f) := ⟨B,fun x => x,by omega,h⟩

private lemma copyOne {n} (B : Bank n) (g : Gate) (good : Good g) (f : Nat → BitFn n)
    (hf : ∀ i, B.Has (f i)) :
    B.Grow 1 (fun D => D.Has (fun x => g.op.eval (g.inputs.map (fun i => f i x)))) := by
  obtain ⟨op,r⟩ := g
  obtain ⟨hop,hlen⟩ := good
  change op ∈ ({GateOp.and,.or,.not} : Set GateOp) at hop
  change r.length ≤ 2 at hlen
  change B.Grow 1 (fun D => D.Has (fun x => op.eval (r.map (fun i => f i x))))
  rcases r with _ | ⟨i, _ | ⟨j,_ | ⟨z,l⟩⟩⟩
  · rcases hop with h|h|h
    · rw [show op=.and from h]; exact B.const true
    · rw [show op=.or from h]; exact B.const false
    · rw [show op=.not from h]; exact B.const true
  · rcases hop with h|h|h
    · rw [show op=.and from h]; simpa [GateOp.eval] using keepOne (hf i)
    · rw [show op=.or from h]; simpa [GateOp.eval] using keepOne (hf i)
    · rw [show op=.not from h]; exact inv (hf i)
  · rcases hop with h|h|h
    · rw [show op=.and from h]; simpa [GateOp.eval] using meet (hf i) (hf j)
    · rw [show op=.or from h]; simpa [GateOp.eval] using join (hf i) (hf j)
    · rw [show op=.not from h]; exact inv (hf i)
  · simp at hlen

private def wire {n : Nat} (gs : List Gate) (i : Nat) (x : Fin n → Bool) : Bool :=
  ((⟨gs,0⟩ : Circuit).wires (List.ofFn x)).getD i false

private lemma copyLength (gs : List Gate) (x : List Bool) :
    ((⟨gs,0⟩ : Circuit).wires x).length = x.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    simp [Circuit.wires,List.foldl_append] at ih ⊢
    omega

private lemma wirePush {n : Nat} (gs : List Gate) (g : Gate) (j : Nat) (x : Fin n → Bool) :
    wire (gs++[g]) j x =
      if j<n+gs.length then wire gs j x else if j=n+gs.length then
        g.op.eval (g.inputs.map (fun i=>wire gs i x)) else false := by
  let ws := (⟨gs,0⟩ : Circuit).wires (List.ofFn x)
  let b := g.op.eval (g.inputs.map (fun i=>wire gs i x))
  have hl : ws.length=n+gs.length := by simp [ws,copyLength]
  have he : wire (gs++[g]) j x = (ws++[b]).getD j false := by
    simp [wire,ws,b,Circuit.wires,List.foldl_append]
  rw [he]
  split_ifs with a a
  · rw [List.getD_append _ _ _ _ (by omega)];rfl
  · rw [← hl] at a
    subst j
    simp [b]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma copyProj {n : Nat} (B : Bank n) (C : Circuit) {k : Nat}
    (π : (Fin n→Bool)→Fin k→Bool) (hf : FanInTwo C) (_hr : ReadsBack k C)
    (ins : ∀ j : Fin k, B.Has (fun x => π x j)) (zero : B.Has (fun _=>false)) :
    B.Grow C.size (fun D => D.Has (fun x=>C.eval (List.ofFn (π x)))) := by
  let val (gs : List Gate) (i : Nat) := fun x => wire gs i (π x)
  have make (gs : List Gate) (good : ∀ g ∈ gs, Good g) :
      B.Grow gs.length (fun D => ∀ i, D.Has (val gs i)) := by
    induction gs using List.reverseRecOn with
    | nil =>
      apply Grow.pure
      intro i
      by_cases hi : i<k
      · have eqn : val [] i = (fun x => π x ⟨i,hi⟩) := by
          funext x
          simp [val,wire,Circuit.wires,List.getD_eq_getElem?_getD,hi]
        rw [eqn]; exact ins ⟨i,hi⟩
      · have eqn : val [] i = (fun _ => false) := by
          funext x
          simp [val,wire,Circuit.wires,List.getD_eq_getElem?_getD,hi]
        rw [eqn]; exact zero
    | append_singleton gs g ih =>
      obtain ⟨D,e,c,h⟩ := ih (fun z hz => good z (by simp [hz]))
      obtain ⟨E,f,d,t⟩ := copyOne D g (good g (by simp)) (val gs) h
      refine ⟨E,fun a=>f (e a),by simp;omega,?_⟩
      intro j
      by_cases hl : j<k+gs.length
      · have eqn : val (gs++[g]) j = val gs j := by
          funext x; simp [val,wirePush,hl]
        rw [eqn]; exact f (h j)
      · by_cases hj : j=k+gs.length
        · have eqn : val (gs++[g]) j = (fun x=>g.op.eval (g.inputs.map fun i=>val gs i x)) := by
            funext x; simp [val,wirePush,hl,hj]
          rw [eqn]; exact t
        · have eqn : val (gs++[g]) j = (fun _ => false) := by
            funext x; simp [val,wirePush,hl,hj]
          rw [eqn]; exact f (e zero)
  obtain ⟨D,e,c,h⟩ := make C.gates hf
  exact ⟨D,e,c,h C.output⟩

end PEqualNP.Outside.L_meta_25586_aux

namespace PEqualNP.Outside.L_meta_25586_aux
open PEqualNP.Outside.L_meta_25586_aux
open Builder Builder.Bank Eval Guard502
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

abbrev NamesIn (k : Nat) := Fin (k+k) → Bool
def rowFin (k : Nat) (x : NamesIn k) : Fin (2^k) := ⟨Name.row k x,Name.nameLt _ x⟩
def slotWord {k slots : Nat} (keyAt : Fin slots → Fin (2^k) → Fin (2^k)) (s : Fin slots)
    (x : NamesIn k) := (keyAt s (rowFin k x)).val
def accept (k r w : Nat) (x : NamesIn k) :=
  decide (rowWord k r w (Name.row k x)<2^(k-(k+1)/2)) &&
  decide (colWord k r w (Name.col k x)<2^(k-(k+1)/2))

lemma rowInput (k : Nat) (x : NamesIn k) :
    List.ofFn (fun j : Fin k => x (Fin.castAdd k j)) =
    (List.range k).map (fun j => (rowFin k x).val.testBit j) := by
  apply List.ext_getElem
  · simp
  · intro i hl hr
    have hi : i<k := by simpa using hl
    simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
    exact (Name.nameBit (fun j : Fin k => Fin.castAdd k j) x ⟨i,hi⟩).symm

lemma anyEq {k r slots : Nat} (keyAt : Fin slots → Fin (2^k) → Fin (2^k))
    (cover : ∀ row w : Fin (2^k), rowWord k r w.val row.val < 2^(k-(k+1)/2) →
      ∃ s, keyAt s row=w) (x : NamesIn k) :
    (List.finRange slots).any (fun s => accept k r (slotWord keyAt s x) x) =
      (List.range (2^k)).any (fun w => accept k r w x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_finRange,List.mem_range,true_and]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨slotWord keyAt s x,(keyAt s _).isLt,hs⟩
  · rintro ⟨w,hw,ha⟩
    have hpass : rowWord k r w (Name.row k x)<2^(k-(k+1)/2) :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
    obtain ⟨s,hs⟩ := cover (rowFin k x) ⟨w,hw⟩ hpass
    exact ⟨s,by simpa only [slotWord,hs] using ha⟩

end PEqualNP.Outside.L_meta_25586_aux

namespace PEqualNP.Outside.L_meta_25586_aux.V37
open Builder Builder.Bank Eval
variable {k n : Nat} {B : Bank n}

lemma rotAny {W : Word n} (s : Nat) (hk : 0<k)
    (h : HasWord k B W) (hw : ∀x,W x<2^k) :
    HasWord k B (fun x => rot k s (W x)) := by
  simpa only [rot,Nat.mod_mod] using rotated h (Nat.mod_lt s hk) hw

lemma roundAny {W V : Word n} (hk : 0<k) (d sh c : Nat) (w : HasWord k B W) (v : HasWord k B V)
    (bw : ∀x,W x<2^k) (bv : ∀x,V x<2^k) :
    B.Grow (k*19) (fun D => HasWord k D (fun x => round k d sh c (W x) (V x))) := by
  have a := rotAny d hk v bv
  have b := rotAny (k-d) hk v bv
  have key := rotAny sh hk w bw
  obtain ⟨D,e,de,t⟩ := xorWords hk v a
  obtain ⟨E,f,ef,u⟩ := xorWords hk t (wordLift e b)
  obtain ⟨F,g,fg,p⟩ := nonlinear hk u
  obtain ⟨G,h,gh,q⟩ := xorWords hk p (wordLift g (wordLift f (wordLift e key)))
  obtain ⟨H,i,ih,q'⟩ := Eval.xorConst hk q c
  exact ⟨H,fun h' => i (h (g (f (e h')))),by omega,q'⟩

def walk (k t d initial : Nat) (shift salt : Nat → Nat) (w u : Nat) : Nat :=
  (List.range t).foldl (fun x j => round k d (shift j) (3^(k+salt j)%2^k) w x) (rot k initial w ^^^ u)

lemma extendWalk (k t d initial : Nat) (sh salt : Nat → Nat) (w u : Nat) :
    walk k (t+1) d initial sh salt w u = round k d (sh t) (3^(k+salt t)%2^k) w (walk k t d initial sh salt w u) := by
  simp [walk,List.range_succ,List.foldl_append]

lemma walkBound (k t d initial : Nat) (sh salt : Nat → Nat) (w u : Nat) (bu : u<2^k) :
    walk k t d initial sh salt w u < 2^k := by
  cases t with
  | zero => exact Nat.xor_lt_two_pow (Nat.mod_lt _ (by positivity)) bu
  | succ t => rw [extendWalk];exact roundBound (Nat.mod_lt _ (by positivity))

lemma emitWalk {W U : Word n} (hk:0<k) (t d initial : Nat) (sh salt : Nat → Nat)
    (hw : HasWord k B W) (hu : HasWord k B U) (bw : ∀x,W x<2^k) (bu : ∀x,U x<2^k) :
    B.Grow (4*k+19*k*t) (fun D => HasWord k D (fun x => walk k t d initial sh salt (W x) (U x))) := by
  induction t with
  | zero =>
    simpa [walk,Nat.mul_comm] using xorWords hk (rotAny initial hk hw bw) hu
  | succ t ih =>
    obtain ⟨D,e,de,p⟩ := ih
    obtain ⟨E,f,ef,q⟩ := roundAny hk d (sh t) (3^(k+salt t)%2^k) (wordLift e hw) p bw (fun x => walkBound _ _ _ _ _ _ _ _ (bu x))
    refine ⟨E,fun v => f (e v),?_,?_⟩
    · rw [Nat.mul_succ];omega
    · simpa only [extendWalk] using q

lemma verify {W U V : Word n} (hk : 0<k) (r low : Nat)
    (hw : HasWord k B W) (hu : HasWord k B U) (hv : HasWord k B V)
    (bw : ∀x,W x<2^k) (bu : ∀x,U x<2^k) (bv : ∀x,V x<2^k) :
    B.Grow (38*k*r+10*k+5) (fun D => D.Has (fun x =>
      decide (Guard502.rowWord k r (W x) (U x)<2^low) && decide (Guard502.colWord k r (W x) (V x)<2^low))) := by
  obtain ⟨D,e,de,a⟩ := emitWalk hk r 1 1 (fun j => 2*j) (fun j => j+1) hw hu bw bu
  obtain ⟨E,f,ef,u⟩ := testHigh low a (fun x => walkBound _ _ _ _ _ _ _ _ (bu x))
  obtain ⟨F,g,fg,b⟩ := emitWalk hk r 2 3 (fun j => 3*(j+1)+1) (fun j => r+(j+1)) (wordLift f (wordLift e hw))
    (wordLift f (wordLift e hv)) bw bv
  obtain ⟨G,h,hg,v⟩ := testHigh low b (fun x => walkBound _ _ _ _ _ _ _ _ (bv x))
  obtain ⟨H,i,ih,p⟩ := meet (h (g u)) v
  refine ⟨H,fun v => i (h (g (f (e v)))),?_,p⟩
  simp only [Nat.mul_assoc] at *
  omega
end PEqualNP.Outside.L_meta_25586_aux.V37

namespace PEqualNP.Outside.L_meta_25586_aux
open PEqualNP.Outside.L_meta_25586_aux
open Builder Builder.Bank Eval Guard502
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover



theorem buildShared (k r slots cost : Nat) (hk : 0 < k) (hs : 0 < slots)
    (keyAt : Fin slots → Fin (2^k) → Fin (2^k))
    (cover : ∀ row w : Fin (2^k), rowWord k r w.val row.val < 2^(k-(k+1)/2) →
      ∃ s,keyAt s row=w)
    (makeKey : ∀ (D : Bank (k+k)) (s : Fin slots),
      (Bank.empty (k+k)).Ext D → D.Has (fun _ => false) →
      D.Grow cost (fun E => HasWord k E (slotWord keyAt s))) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (k+k) C ∧
      C.size ≤ slots*(cost+64*(k+1)*(r+1)) ∧
      ∀ x, C.eval (List.ofFn x)=(List.range (2^k)).any (fun w=>accept k r w x) := by
  let init := Bank.empty (k+k)
  let budget := 38*k*r + 10*k + 5
  let f (s : Fin slots) (x : NamesIn k) := accept k r (slotWord keyAt s x) x
  obtain ⟨B,e,de,zero⟩ := init.const false
  have oneSlot (D : Bank (k+k)) (ext : B.Ext D) (s : Fin slots) :
      D.Grow (cost+budget) (fun E => E.Has (f s)) := by
    obtain ⟨E,a,ec,key⟩ := makeKey D s (fun h => ext (e h)) (ext zero)
    have row (i : Int) := a (ext (e (Name.nameSig (k:=k) hk (fun j => Fin.castAdd k j) i)))
    have col (i : Int) := a (ext (e (Name.nameSig (k:=k) hk (fun j => Fin.natAdd k j) i)))
    obtain ⟨F,b,fc,v⟩ := V37.verify hk r (k-(k+1)/2) key row col
      (fun x=>(keyAt s (rowFin k x)).isLt) (Name.nameLt _) (Name.nameLt _)
    exact ⟨F,fun h=>b (a h),by dsimp [budget];omega,v⟩
  obtain ⟨D,d,cd,wires⟩ := collectSum B f (fun _ => cost+budget) oneSlot
  obtain ⟨E,a,ce,t⟩ := anyBits (List.finRange slots) f (fun s _=>wires s)
  have gap : budget+3≤64*(k+1)*(r+1) := by dsimp [budget]; nlinarith [Nat.zero_le (k*r)]
  have mp := Nat.mul_le_mul_left slots (Nat.add_le_add_left gap cost)
  have total : E.gates.length ≤ slots*(cost+64*(k+1)*(r+1)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at cd
    change B.gates.length ≤ 0+1 at de
    simp only [List.length_finRange] at ce
    simp only [Nat.mul_add] at mp cd ⊢
    omega
  obtain ⟨idx,ilt,correct⟩ := t
  exact ⟨⟨E.gates,idx⟩,E.fan,E.back,total,fun x => (correct x).trans (anyEq keyAt cover x)⟩
end PEqualNP.Outside.L_meta_25586_aux

namespace PEqualNP.Outside.L_meta_25586_aux.corpus

open PEqualNP.Outside.L_meta_25582_aux

def rowStart (k row key : ℕ) : ℕ := rotF k 1 key ^^^ row

def rowPub (k row : ℕ) (cs : ℕ → ℕ) (s : ℕ) (z : ℤ) : Bool :=
  xor (pz k row (z + 3 - 2 * (s : ℤ))) (pz k (cs s) z)

theorem preF_line {k word : ℕ} (hk : 0 < k) (hw : word < 2 ^ k) (z : ℤ) :
    pz k (preF k word) z = befZ (pz k word) z := by
  rw [pz_preF hk hw, befZ_eq]


theorem row_line {k row key : ℕ} (hk : 0 < k) (hu : row < 2 ^ k) (hw : key < 2 ^ k)
    (cs : ℕ → ℕ) (hc : ∀ s, cs s < 2 ^ k) (s : ℕ) (z : ℤ) :
    pz k (st k row cs key s) z =
      stZ (rowPub k row cs) (pz k (rowStart k row key)) s z := by
  induction s generalizing z with
  | zero => rfl
  | succ s ih =>
    have ihf : stZ (rowPub k row cs) (pz k (rowStart k row key)) s =
        pz k (st k row cs key s) := funext fun a => (ih a).symm
    rw [stZ_succ, ihf, pz_st_succ hk hw, preF_line hk (st_lt hu hc key s)]
    simp only [rowPub, rowStart, pz_xor, pz_rotF hk hw]
    have hpub : z + 3 - 2 * ((s + 1 : ℕ) : ℤ) = z + 1 - 2 * (s : ℤ) := by push_cast; ring
    rw [hpub]
    have hz : z + 1 - 2 * (s : ℤ) - ((1 : ℕ) : ℤ) = z - ((2 * s : ℕ) : ℤ) := by push_cast; ring
    rw [hz]
    generalize befZ (pz k (st k row cs key s)) z = a
    generalize pz k key (z - ((2 * s : ℕ) : ℤ)) = b
    generalize pz k row (z + 1 - 2 * (s : ℤ)) = c
    generalize pz k (cs (s + 1)) z = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

def cutoff (k r q : ℕ) : ℤ := (k : ℤ) + ((k - q : ℕ) : ℤ) - 2 * (r : ℤ) + 3

def maskAbove (cut : ℤ) (start : ℤ → Bool) (z : ℤ) : Bool :=
  if z < cut then start z else false


theorem pre_cone {r : ℕ} (hr : 5 ≤ r) (pub : ℕ → ℤ → Bool)
    (a b : ℤ → Bool) (z : ℤ)
    (hag : ∀ y, z + 4 - 2 * (r : ℤ) ≤ y → y ≤ z + 3 * (r : ℤ) → a y = b y) :
    befZ (stZ pub a (r - 1)) z = befZ (stZ pub b (r - 1)) z := by
  have hr' : (((r - 1 : ℕ) : ℤ)) = (r : ℤ) - 1 := by omega
  have hlo : loZ (r - 1) = -2 * ((r : ℤ) - 1) + 3 := by
    rw [loZ, if_neg (by omega), hr']
  apply befZ_agree
  intro j hj₁ hj₂
  apply zdep
  intro y hy₁ hy₂
  rw [hlo] at hy₁
  rw [hr'] at hy₂
  exact hag y (by omega) (by omega)


theorem ordinary_shared {k r e q n : ℕ} (hqr : q ≤ k)
    (hbal : k + e + 3 = 5 * r) (hnr : n + 4 ≤ r)
    (pub : ℕ → ℤ → Bool) (cb : ℕ → Bool) (w : ℕ)
    (htr : ∀ j < n, grd k pub (cutoff k r q) (cntC cb) j w = cb j)
    (hwt : e + q ≤ cntC cb n) :
    ∀ b < q, befZ (stZ pub (pz k w) (r - 1)) ((k - q : ℕ) + (b : ℤ)) =
      befZ (stZ pub (maskAbove (cutoff k r q) (pz k w)) (r - 1))
        ((k - q : ℕ) + (b : ℤ)) := by
  intro b hb
  let H := cutoff k r q
  let z : ℤ := ((k - q : ℕ) : ℤ) + (b : ℤ)
  have hagree : ∀ a < H, pz k w a = maskAbove H (pz k w) a := by
    intro a ha; simp [maskAbove, ha]
  have h := (front82 k n pub H cb w htr _ hagree (r - 1)).2 z
  apply h
  have hround : r - 1 + 1 = r := by omega
  rw [hround, front_val, min_eq_left (by omega : n ≤ r - 4)]
  dsimp [z, H, cutoff]
  omega


theorem clipped_future {k r q b : ℕ} (hr : 5 ≤ r) (pub : ℕ → ℤ → Bool)
    (a c : ℤ → Bool)
    (hag : ∀ y, ((k - q : ℕ) : ℤ) + b + 4 - 2 * (r : ℤ) ≤ y →
      y < cutoff k r q → a y = c y) :
    befZ (stZ pub (maskAbove (cutoff k r q) a) (r - 1)) (((k - q : ℕ) : ℤ) + b) =
      befZ (stZ pub (maskAbove (cutoff k r q) c) (r - 1)) (((k - q : ℕ) : ℤ) + b) := by
  apply pre_cone hr
  intro y hy _
  by_cases h : y < cutoff k r q
  · simp [maskAbove, h, hag y hy h]
  · simp [maskAbove, h]

end PEqualNP.Outside.L_meta_25586_aux.corpus

namespace PEqualNP.Outside.L_meta_25586_aux.cut

open PEqualNP.Outside.L_meta_25582_aux

def tracePrefix (k : Nat) (pub : Nat → Int → Bool) (cut : Int) (w : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let h := tracePrefix k pub cut w j
    h + (grd k pub cut (fun _ => h) j w).toNat

def adaptiveTrace (k : Nat) (pub : Nat → Int → Bool) (cut : Int) (w j : Nat) : Bool :=
  grd k pub cut (fun _ => tracePrefix k pub cut w j) j w

theorem adaptiveTrace_count (k : Nat) (pub : Nat → Int → Bool) (cut : Int) (w : Nat) :
    ∀ j, cntC (adaptiveTrace k pub cut w) j = tracePrefix k pub cut w j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    change cntC (adaptiveTrace k pub cut w) j +
        (if adaptiveTrace k pub cut w j = true then 1 else 0) =
      tracePrefix k pub cut w j + (adaptiveTrace k pub cut w j).toNat
    have hbit (b : Bool) : (if b = true then 1 else 0) = b.toNat := by
      cases b <;> decide
    rw [ih, hbit]

theorem adaptiveTrace_realizes (k : Nat) (pub : Nat → Int → Bool) (cut : Int) (w j : Nat) :
    grd k pub cut (cntC (adaptiveTrace k pub cut w)) j w = adaptiveTrace k pub cut w j := by
  simp only [grd, plZ, adaptiveTrace_count, adaptiveTrace]

def upperZero (k : Nat) (w : Nat) (cut : Int) (z : Int) : Bool :=
  if z < cut then pz k w z else false

theorem trace_agreement (k n r w : Nat) (pub : Nat → Int → Bool) (cut i : Int)
    (cb : Nat → Bool) (hr : n + 4 ≤ r)
    (htrace : ∀ j < n, grd k pub cut (cntC cb) j w = cb j)
    (hi : i + 3 * (r : Int) < cut + (cntC cb n : Int)) :
    befZ (stZ pub (pz k w) (r - 1)) i =
      befZ (stZ pub (upperZero k w cut) (r - 1)) i := by
  have h := (front82 k n pub cut cb w htrace (upperZero k w cut)
      (fun z hz => by simp [upperZero, hz]) (r - 1)).2
  apply h
  rw [show r - 1 + 1 = r by omega, front_val,
    show min n (r - 4) = n by omega]
  omega

def ordinaryCut (k r q : Nat) : Int :=
  (k : Int) + ((k : Int) - q) - 2 * (r : Int) + 3

theorem ordinary_agreement (k r e q n w : Nat) (pub : Nat → Int → Bool)
    (he : k + e + 3 = 5 * r) (hr : n + 4 ≤ r) (_hq : 0 < q)
    (cb : Nat → Bool) (htrace : ∀ j < n, grd k pub (ordinaryCut k r q) (cntC cb) j w = cb j)
    (heavy : e + q - 1 < cntC cb n) {i : Nat} (hi : i < k) :
    befZ (stZ pub (pz k w) (r - 1)) i =
      befZ (stZ pub (upperZero k w (ordinaryCut k r q)) (r - 1)) i := by
  refine trace_agreement k n r w pub (ordinaryCut k r q) i cb hr htrace ?_
  unfold ordinaryCut
  omega

def guardTop (cut : Int) (o : Nat → Nat) (j : Nat) : Int :=
  cut + (o j : Int) - 1

theorem guard_window (k n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k) {j : Nat} (hj : j < n) :
    ldZ cut (cntC cb) (n - 1) ≤ ldZ cut (cntC cb) j ∧
    guardTop cut (cntC cb) j < ldZ cut (cntC cb) (n - 1) + (k : Int) := by
  have hm := cntC_mono cb j (n - 1) (by omega)
  have hmOrd := hm.1
  have hmDiff := hm.2
  unfold ldZ guardTop
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  omega

theorem rank_child (t : Nat) (z j : Int) (hj : -1 ≤ j) :
    z + loZ (t + 1) ≤ z + j + loZ t := by
  have h := loZ_succ t
  omega

theorem rank_injection (t : Nat) (z : Int) :
    z + loZ (t + 1) ≤ z + 1 - 2 * (t : Int) := by
  have h := loZ_succ t
  omega

theorem rank_child_strict (t : Nat) (z j : Int) (ht : 3 ≤ t) (hj : -1 ≤ j) :
    z + loZ (t + 1) < z + j + loZ t := by
  unfold loZ
  split_ifs <;> push_cast <;> omega

theorem guard_left (cut : Int) (o : Nat → Nat) (j : Nat) :
    plZ cut o j + loZ (4 + j) = ldZ cut o j := by
  rw [loZ4]
  unfold plZ ldZ
  ring

theorem guard_right (cut : Int) (o : Nat → Nat) (j : Nat) :
    plZ cut o j + 2 + 3 * ((4 + j : Nat) : Int) = guardTop cut o j := by
  unfold plZ guardTop
  push_cast
  ring

def liftedGuard (pub : Nat → Int → Bool) (start : Int → Bool) (cut : Int)
    (o : Nat → Nat) (j : Nat) : Bool :=
  let a := plZ cut o j
  let s := stZ pub start (4 + j)
  xor (xor (s a) (s (a + 1))) (s (a + 2))

theorem liftedGuard_split (pub : Nat → Int → Bool) (a b : Int → Bool)
    (cut : Int) (o : Nat → Nat) (j : Nat)
    (h : ∀ y, ldZ cut o j < y → y ≤ guardTop cut o j → a y = b y) :
    xor (liftedGuard pub a cut o j) (a (ldZ cut o j)) =
      xor (liftedGuard pub b cut o j) (b (ldZ cut o j)) := by
  let z := plZ cut o j
  let n := 4 + j
  have hn : 3 + j + 1 = n := by omega
  have hleft : z + loZ n = ldZ cut o j := guard_left cut o j
  have hright : z + 2 + 3 * (n : Int) = guardTop cut o j := guard_right cut o j
  have hlead := zlead pub a b (3 + j) (by omega) z
    (fun y hy1 hy2 => by
      rw [hn, hleft] at hy1
      rw [hn] at hy2
      exact h y (by omega) (by omega))
  rw [hn, hleft] at hlead
  have haar (v : Int) (hv1 : 1 ≤ v) (hv2 : v ≤ 2) :
      stZ pub a n (z+v) = stZ pub b n (z+v) := by
    apply zdep
    intro y hy1 hy2
    exact h y (by omega) (by omega)
  have h1 := haar 1 (by omega) (by omega)
  have h2 := haar 2 (by omega) (by omega)
  change xor (xor (xor (stZ pub a n z) (stZ pub a n (z+1))) (stZ pub a n (z+2)))
      (a (ldZ cut o j)) =
    xor (xor (xor (stZ pub b n z) (stZ pub b n (z+1))) (stZ pub b n (z+2)))
      (b (ldZ cut o j))
  rw [h1,h2]
  have order (x y z v : Bool) : xor (xor (xor x y) z) v = xor (xor (xor x v) y) z := by
    cases x <;> cases y <;> cases z <;> cases v <;> rfl
  rw [order (stZ pub a n z), order (stZ pub b n z), hlead]

private theorem xor_solve (x a b c d out : Bool)
    (h : xor (xor (xor (xor a x) b) c) d = out) :
    x = xor (xor (xor (xor out a) b) c) d := by
  cases x <;> cases a <;> cases b <;> cases c <;> cases d <;> cases out <;> simp_all

theorem liftedGuard_pivot (pub : Nat → Int → Bool) (start : Int → Bool) (cut : Int)
    (o : Nat → Nat) (j : Nat) (cb : Bool)
    (h : liftedGuard pub start cut o j = cb) :
    let z := plZ cut o j
    start (ldZ cut o j) =
      xor (xor (xor (xor cb (befZ (stZ pub start (3 + j)) z))
        (pub (4 + j) z)) (stZ pub start (4 + j) (z + 1)))
        (stZ pub start (4 + j) (z + 2)) := by
  let z := plZ cut o j
  have hinj : z + 1 - 2 * ((3 + j : Nat) : Int) = ldZ cut o j := by
    dsimp [z, plZ, ldZ]
    push_cast
    ring
  have ht : 3 + j + 1 = 4 + j := by omega
  have hs : stZ pub start (4 + j) z = xor (xor (befZ (stZ pub start (3 + j)) z)
      (start (ldZ cut o j))) (pub (4 + j) z) := by
    have hm := stZ_succ pub start (3 + j) z
    rw [ht, hinj] at hm
    exact hm
  apply xor_solve
  change xor (xor (stZ pub start (4 + j) z) (stZ pub start (4 + j) (z + 1)))
    (stZ pub start (4 + j) (z + 2)) = cb at h
  rw [hs] at h
  exact h

theorem guard_pivot_descending (cut : Int) (cb : Nat → Bool) {j j' : Nat} (hj : j < j') :
    ldZ cut (cntC cb) j' < ldZ cut (cntC cb) j := by
  have hm := cntC_mono cb j j' (by omega)
  have hmOrd := hm.1
  have hmDiff := hm.2
  unfold ldZ
  omega

theorem guard_pivot_le_top (cut : Int) (o : Nat → Nat) (j : Nat) :
    ldZ cut o j ≤ guardTop cut o j := by
  unfold ldZ guardTop
  omega

theorem guard_pivot_in_window (k n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k) {j : Nat} (hj : j < n) :
    ldZ cut (cntC cb) (n - 1) ≤ ldZ cut (cntC cb) j ∧
    ldZ cut (cntC cb) j < ldZ cut (cntC cb) (n - 1) + (k : Int) := by
  obtain ⟨ha, hb⟩ := guard_window k n cut cb hn hk hj
  exact ⟨ha, lt_of_le_of_lt (guard_pivot_le_top cut (cntC cb) j) hb⟩

theorem guard_pivot_residues_injective (k n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k) :
    Function.Injective (fun j : Fin n =>
      ((ldZ cut (cntC cb) j.val) % (k : Int)).toNat) := by
  intro a b he
  obtain ⟨ha0, ha1⟩ := guard_pivot_in_window k n cut cb hn hk a.isLt
  obtain ⟨hb0, hb1⟩ := guard_pivot_in_window k n cut cb hn hk b.isLt
  have h0 : 0 < k := by omega
  have he' : ldZ cut (cntC cb) a.val % (k : Int) =
      ldZ cut (cntC cb) b.val % (k : Int) := by
    exact_mod_cast (toNat_cast h0 _).symm.trans ((congrArg Int.ofNat he).trans (toNat_cast h0 _))
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (int_mod_ne (by omega : (0 : Int) < k)
      (guard_pivot_descending cut cb hlt) (by omega)) he'.symm
  · exact (int_mod_ne (by omega : (0 : Int) < k)
      (guard_pivot_descending cut cb hgt) (by omega)) he'

theorem guard_pre_cell (k n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k) {j : Nat} (hj : j < n)
    (d : Int) (hd0 : -1 ≤ d) (hd1 : d ≤ 3) :
    let l := ldZ cut (cntC cb) (n - 1)
    let p := ldZ cut (cntC cb) j
    let z := plZ cut (cntC cb) j
    let t := 3 + j
    p < (z + d) + loZ t ∧ l ≤ (z + d) + loZ t ∧
      (z + d) + 3 * (t : Int) ≤ l + (k : Int) - 1 := by
  dsimp only
  have hw := guard_window k n cut cb hn hk hj
  have hl := guard_left cut (cntC cb) j
  have hh := guard_right cut (cntC cb) j
  have hRank := rank_child_strict (3 + j) (plZ cut (cntC cb) j) d (by omega) hd0
  rw [show 3 + j + 1 = 4 + j by omega, hl] at hRank
  refine ⟨hRank, by omega, ?_⟩
  push_cast at hh ⊢
  omega

theorem guard_side_cell (k n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k) {j : Nat} (hj : j < n)
    (d : Int) (hd0 : 1 ≤ d) (hd1 : d ≤ 2) :
    let l := ldZ cut (cntC cb) (n - 1)
    let p := ldZ cut (cntC cb) j
    let z := plZ cut (cntC cb) j
    let t := 4 + j
    p < (z + d) + loZ t ∧ l ≤ (z + d) + loZ t ∧
      (z + d) + 3 * (t : Int) ≤ l + (k : Int) - 1 := by
  dsimp only
  have hw := guard_window k n cut cb hn hk hj
  have hl := guard_left cut (cntC cb) j
  have hh := guard_right cut (cntC cb) j
  refine ⟨by omega, by omega, ?_⟩
  omega

theorem ranked_start_unique (k n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k)
    (pub : Nat → Int → Bool) (a b : Int → Bool)
    (hA : ∀ j < n, liftedGuard pub a cut (cntC cb) j = cb j)
    (hB : ∀ j < n, liftedGuard pub b cut (cntC cb) j = cb j)
    (hfree : ∀ z, ldZ cut (cntC cb) (n - 1) ≤ z →
      z < ldZ cut (cntC cb) (n - 1) + (k : Int) →
      (∀ j < n, ldZ cut (cntC cb) j ≠ z) → a z = b z) :
    ∀ z, ldZ cut (cntC cb) (n - 1) ≤ z →
      z < ldZ cut (cntC cb) (n - 1) + (k : Int) → a z = b z := by
  let low := ldZ cut (cntC cb) (n - 1)
  let hi := low + (k : Int)
  have huniq (m : Nat) : ∀ z, low ≤ z → z < hi → (hi - z).toNat = m → a z = b z := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro z hz0 hz1 hz
      by_cases hp : ∃ j < n, ldZ cut (cntC cb) j = z
      · obtain ⟨j, hj, he⟩ := hp
        have hw := (guard_window k n cut cb hn hk hj).2
        have hguard : ∀ y, ldZ cut (cntC cb) j < y →
            y ≤ guardTop cut (cntC cb) j → a y = b y := by
          intro y hy0 hy1
          have hyl : low ≤ y := by omega
          have hyh : y < hi := by
            change guardTop cut (cntC cb) j < hi at hw
            omega
          exact ih (hi - y).toNat (by omega) y hyl hyh rfl
        have hsplit := liftedGuard_split pub a b cut (cntC cb) j hguard
        rw [hA j hj, hB j hj, he] at hsplit
        have cancel (u v w : Bool) (h : xor u v = xor u w) : v = w := by
          cases u <;> cases v <;> cases w <;> simp_all
        exact cancel _ _ _ hsplit
      · exact hfree z hz0 hz1 (fun j hj he => hp ⟨j, hj, he⟩)
  exact fun z hz0 hz1 => huniq (hi - z).toNat z hz0 hz1 rfl

end PEqualNP.Outside.L_meta_25586_aux.cut

namespace PEqualNP.Outside.L_meta_25586_aux.Structural

open PEqualNP.Outside.L_meta_25582_aux


def descending (solve : (Int → Bool) → Int → Bool) :
    Nat → Int → (Int → Bool) → Int → Bool
  | 0, _, seed => seed
  | n+1, p, seed =>
    let tail := descending solve n (p+1) seed
    fun z => if z = p then solve tail p else tail z

theorem descending_correct (solve : (Int → Bool) → Int → Bool)
    (tri : ∀ a b p, (∀ z, p < z → a z = b z) → solve a p = solve b p)
    (seed reference : Int → Bool) (n : Nat) (p : Int)
    (hfree : ∀ z, p + n ≤ z → seed z = reference z)
    (heq : ∀ z, p ≤ z → z < p + n → solve reference z = reference z) :
    ∀ z, p ≤ z → descending solve n p seed z = reference z := by
  induction n generalizing p with
  | zero =>
    intro z hz
    exact hfree z (by simpa using hz)
  | succ n ih =>
    have htail : ∀ z, p+1 ≤ z → descending solve n (p+1) seed z = reference z :=
      ih (p+1) (fun z hz => hfree z (by omega))
        (fun z hz hz' => heq z (by omega) (by omega))
    intro z hz
    simp only [descending]
    by_cases he : z = p
    · subst z
      rw [if_pos rfl, tri _ reference p (fun j hj => htail j (by omega))]
      exact heq _ (by omega) (by omega)
    · rw [if_neg he]
      exact htail _ (by omega)

theorem descending_outside (solve : (Int → Bool) → Int → Bool)
    (n : Nat) (p : Int) (seed : Int → Bool) (z : Int)
    (hz : z < p ∨ p + n ≤ z) : descending solve n p seed z = seed z := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [descending, if_neg (by omega : z ≠ p)]
    exact ih (p+1) (by omega)

theorem descending_equation (solve : (Int → Bool) → Int → Bool)
    (tri : ∀ a b p, (∀ z, p < z → a z = b z) → solve a p = solve b p)
    (n : Nat) (p : Int) (seed : Int → Bool) (z : Int) (hl : p ≤ z) (hu : z < p+n) :
    descending solve n p seed z = solve (descending solve n p seed) z := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    let tail := descending solve n (p+1) seed
    have agree : ∀ j, z < j → descending solve (n+1) p seed j = tail j := by
      intro j hj
      simp only [descending, if_neg (by omega : j ≠ p), tail]
    rw [tri _ tail z agree]
    by_cases hp : z = p
    · subst z
      simp only [descending, if_pos rfl, tail]
    · simp only [descending, if_neg hp, tail]
      exact ih (p+1) (by omega) (by omega)



def lastPre (pub : Nat → Int → Bool) (r : Nat) (x : Int → Bool) (p : Int) : Bool :=
  befZ (stZ pub x (r-1)) (p+2*(r : Int)-3)

def solveStart (pub : Nat → Int → Bool) (r : Nat) (x : Int → Bool) (p : Int) : Bool :=
  xor (lastPre pub r x p) (pub r (p+2*(r : Int)-3))

theorem lastPre_strict (pub : Nat → Int → Bool) (r : Nat) (hr : 5 ≤ r)
    (x y : Int → Bool) (p : Int) (hag : ∀ z, p < z → x z = y z) :
    lastPre pub r x p = lastPre pub r y p := by
  apply befZ_agree
  intro j hj hj'
  apply zdep
  intro z hz _
  apply hag
  have hs : 3 < r-1 := by omega
  simp only [loZ, if_neg (Nat.not_le.mpr hs)] at hz
  omega

theorem solveStart_strict (pub : Nat → Int → Bool) (r : Nat) (hr : 5 ≤ r)
    (x y : Int → Bool) (p : Int) (hag : ∀ z, p < z → x z = y z) :
    solveStart pub r x p = solveStart pub r y p := by
  simp only [solveStart, lastPre_strict pub r hr x y p hag]

theorem passing_solves (pub : Nat → Int → Bool) (r : Nat) (hr : 0 < r)
    (start : Int → Bool) (p : Int) (hpass : stZ pub start r (p+2*(r : Int)-3) = false) :
    solveStart pub r start p = start p := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [stZ_succ] at hpass
  have he : p + 2*((t+1 : Nat) : Int)-3 + 1 - 2*(t : Int) = p := by omega
  rw [he] at hpass
  have bx (a b c : Bool) (h : xor (xor a b) c = false) : xor a c = b := by
    cases a <;> cases b <;> cases c <;> simp_all
  exact bx _ _ _ hpass


def clipped (cut : Int) (x : Int → Bool) (z : Int) : Bool := if z < cut then x z else false




theorem ordinary_recovery (pub : Nat → Int → Bool) (r q : Nat) (hr : 5 ≤ r)
    (p cut : Int) (hwindow : p + q ≤ cut)
    (start free : Int → Bool)
    (hfree : ∀ z, p + q ≤ z → z < cut → free z = start z)
    (hpass : ∀ z, p ≤ z → z < p+q → stZ pub start r (z+2*(r : Int)-3) = false)
    (hpre : ∀ z, p ≤ z → z < p+q →
      lastPre pub r start z = lastPre pub r (clipped cut start) z) :
    ∀ z, p ≤ z → z < cut →
      descending (solveStart pub r) q p (clipped cut free) z = start z := by
  have hc := descending_correct (solveStart pub r) (solveStart_strict pub r hr)
    (clipped cut free) (clipped cut start) q p
    (fun z hz => by by_cases h : z < cut <;> simp [clipped, h, hfree z hz])
    (fun z hz hz' => by
      have hh := passing_solves pub r (by omega) start z (hpass z hz hz')
      simpa only [solveStart, ← hpre z hz hz', clipped, if_pos (by omega : z < cut)] using hh)
  intro z hz hzc
  simpa only [clipped, if_pos hzc] using hc z hz



theorem ordinary_fixed_unique (pub : Nat → Int → Bool) (r q : Nat) (hr : 5 ≤ r)
    (p cut : Int) (hwindow : p + q ≤ cut) (a b : Int → Bool)
    (hout : ∀ z, p+q ≤ z → z < cut → a z = b z)
    (ha : ∀ z, p ≤ z → z < p+q → solveStart pub r (clipped cut a) z = a z)
    (hb : ∀ z, p ≤ z → z < p+q → solveStart pub r (clipped cut b) z = b z) :
    ∀ z, p ≤ z → z < cut → a z = b z := by
  let seed := clipped cut a
  have ag (x : Int → Bool) (hx : ∀ z, p+q ≤ z → z < cut → a z = x z)
      (hh : ∀ z, p ≤ z → z < p+q → solveStart pub r (clipped cut x) z = x z) :
      ∀ z, p ≤ z → z < cut →
        descending (solveStart pub r) q p seed z = x z := by
    have hc := descending_correct (solveStart pub r) (solveStart_strict pub r hr)
      seed (clipped cut x) q p
      (fun z hz => by by_cases h : z < cut <;> simp [seed, clipped, h, hx z hz])
      (fun z hz hz' => by rw [hh z hz hz']; simp [clipped, show z < cut by omega])
    intro z hz hzc
    simpa only [clipped, if_pos hzc] using hc z hz
  intro z hz hzc
  exact (ag a (fun _ _ _ => rfl) ha z hz hzc).symm.trans (ag b hout hb z hz hzc)

end PEqualNP.Outside.L_meta_25586_aux.Structural

namespace PEqualNP.Outside.L_meta_25586_aux.Bounds

def rounds (k r : ℕ) : ℕ := min r ((k + 5) / 5)
def traceLength (k r : ℕ) : ℕ := rounds k r - 4
def tolerance (e q : ℕ) : ℕ := e + q - 1

theorem tolerance_lt_iff {k r e q : ℕ} (hq : 0 < q) :
    tolerance e q < traceLength k r ↔ e + q + 4 ≤ rounds k r := by
  unfold tolerance traceLength
  omega

theorem trace_room {k r e q : ℕ} (hq : 0 < q)
    (h : tolerance e q < traceLength k r) :
    0 < traceLength k r ∧
    5 * traceLength k r + 15 ≤ k ∧
    traceLength k r + 4 = rounds k r ∧
    rounds k r ≤ r ∧
    q ≤ traceLength k r ∧ traceLength k r ≤ k ∧
    5 + tolerance e q ≤ r := by
  have hr : rounds k r ≤ r := Nat.min_le_left _ _
  have hk : rounds k r ≤ (k + 5) / 5 := Nat.min_le_right _ _
  have he := (tolerance_lt_iff hq).mp h
  unfold tolerance traceLength
  omega

theorem full_rounds_iff {k r e : ℕ} (heq : k + e + 3 = 5 * r) :
    rounds k r = r ↔ e ≤ 2 := by
  unfold rounds
  omega

theorem column_window {k r : ℕ} (h : 4 * r + 1 ≤ k) :
    2 * r ≤ k / 2 ∧ 2 * r + 1 ≤ (k + 1) / 2 := by omega

open scoped BigOperators
open Finset


def sparseCodes (n D : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (D + 1)).biUnion fun j =>
    (Finset.univ : Finset (Fin n)).powersetCard j

theorem mem_sparseCodes {n D : ℕ} {s : Finset (Fin n)} :
    s ∈ sparseCodes n D ↔ s.card ≤ D := by
  simp [sparseCodes, Nat.lt_succ_iff]

theorem sparseCodes_card {n D : ℕ} :
    (sparseCodes n D).card = ∑ j ∈ Finset.range (D + 1), Nat.choose n j := by
  classical
  unfold sparseCodes
  rw [Finset.card_biUnion]
  · simp
  · intro j _ l _ hne
    apply Finset.disjoint_left.mpr
    intro s hjs hls
    exact hne ((Finset.mem_powersetCard.mp hjs).2.symm.trans
      (Finset.mem_powersetCard.mp hls).2)


theorem fiber_card_le {k n : ℕ} (pivot : Fin n ↪ Fin k)
    (fiber : Finset (Fin (2 ^ k)))
    (unique : ∀ a ∈ fiber, ∀ b ∈ fiber,
      (∀ i : Fin k, (∀ j, pivot j ≠ i) → a.val.testBit i.val = b.val.testBit i.val) → a = b) :
    fiber.card ≤ 2 ^ (k - n) := by
  classical
  let off : Finset (Fin k) := ((Finset.univ : Finset (Fin n)).map pivot)ᶜ
  let restrict (w : Fin (2 ^ k)) (i : off) : Bool := w.val.testBit i.val.val
  have hcard : off.card = k - n := by simp [off, Finset.card_compl]
  calc
    fiber.card ≤ (Finset.univ : Finset (off → Bool)).card := by
      apply Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _)
      intro a ha b hb heq
      apply unique a ha b hb
      intro i hi
      have hoff : i ∈ off := by
        simp only [off, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and]
        rintro ⟨j, hj⟩
        exact hi j hj
      exact congrFun heq ⟨i, hoff⟩
    _ = 2 ^ (k - n) := by
      simp [hcard]


theorem completion_fiber_card_le {k n : ℕ} (pivot : Fin n ↪ Fin k)
    (realizes : Fin (2 ^ k) → Prop) [DecidablePred realizes]
    (complete : ∀ seed : Fin (2 ^ k), ∃! w : Fin (2 ^ k), realizes w ∧
      ∀ i : Fin k, (∀ j, pivot j ≠ i) → w.val.testBit i.val = seed.val.testBit i.val) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter realizes).card ≤ 2 ^ (k - n) := by
  apply fiber_card_le pivot
  intro a ha b hb hab
  have har : realizes a := (Finset.mem_filter.mp ha).2
  have hbr : realizes b := (Finset.mem_filter.mp hb).2
  obtain ⟨w, _, unique⟩ := complete a
  exact (unique a ⟨har, fun _ _ => rfl⟩).trans
    (unique b ⟨hbr, fun i h => (hab i h).symm⟩).symm

theorem regular_image_card_le {k q : ℕ} (representative : Fin (2 ^ (k - q)) → Fin (2 ^ k)) :
    ((Finset.univ : Finset (Fin (2 ^ (k - q)))).image representative).card ≤ 2 ^ (k - q) := by
  exact Finset.card_image_le.trans_eq (by simp)


theorem candidate_count_le {k q n D : ℕ}
    (regular : Finset (Fin (2 ^ k)))
    (fibers : Finset (Fin n) → Finset (Fin (2 ^ k)))
    (regular_card : regular.card ≤ 2 ^ (k - q))
    (fibers_card : ∀ code ∈ sparseCodes n D, (fibers code).card ≤ 2 ^ (k - n)) :
    (regular ∪ (sparseCodes n D).biUnion fibers).card ≤
      2 ^ (k - q) + 2 ^ (k - n) * (∑ j ∈ Finset.range (D + 1), Nat.choose n j) := by
  classical
  have hex : ((sparseCodes n D).biUnion fibers).card ≤
      (sparseCodes n D).card * 2 ^ (k - n) := by
    calc
      ((sparseCodes n D).biUnion fibers).card ≤ ∑ c ∈ sparseCodes n D, (fibers c).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ sparseCodes n D, 2 ^ (k - n) := Finset.sum_le_sum fibers_card
      _ = _ := by simp
  calc
    (regular ∪ (sparseCodes n D).biUnion fibers).card ≤
        regular.card + ((sparseCodes n D).biUnion fibers).card := Finset.card_union_le _ _
    _ ≤ 2 ^ (k - q) + (sparseCodes n D).card * 2 ^ (k - n) :=
      Nat.add_le_add regular_card hex
    _ = _ := by rw [sparseCodes_card, Nat.mul_comm]


example :
    0 < (1 : ℕ) ∧ 4 * 6 + 1 ≤ 26 ∧ 1 + 1 + 4 ≤ 6 ∧
    26 + 1 + 3 = 5 * 6 ∧ tolerance 1 1 < traceLength 26 6 ∧
    ¬ 3 * 1 + 2 * 1 + 3 ≤ 6 := by decide +kernel


example :
    0 < (1 : ℕ) ∧ 4 * 9 + 1 ≤ 39 ∧ 3 + 1 + 4 ≤ 9 ∧
    39 + 3 + 3 = 5 * 9 ∧ tolerance 3 1 < traceLength 39 9 ∧
    rounds 39 9 = 8 ∧ ¬ 5 * (9 - 4) + 15 ≤ 39 := by decide +kernel


example :
    2 ^ (26 - 1) + 2 ^ (26 - traceLength 26 6) *
      (∑ j ∈ Finset.range (tolerance 1 1 + 1), Nat.choose (traceLength 26 6) j) > 2 ^ 26 := by
  decide +kernel


end PEqualNP.Outside.L_meta_25586_aux.Bounds

namespace PEqualNP.Outside.L_meta_25586_aux.SlotIndex

open scoped BigOperators

def slots (k q n D : Nat) : Nat :=
  2 ^ (k - q) + 2 ^ (k - n) * (∑ j ∈ Finset.range (D + 1), Nat.choose n j)

abbrev Code (n D : Nat) := ↥(Bounds.sparseCodes n D)

theorem slots_pos (k q n D : Nat) : 0 < slots k q n D := by
  unfold slots
  exact (Nat.two_pow_pos _).trans_le (Nat.le_add_right _ _)

abbrev Slot (k q n D : Nat) :=
  Fin (2 ^ (k - q)) ⊕ (Code n D × Fin (2 ^ (k - n)))

theorem slot_card (k q n D : Nat) : Fintype.card (Slot k q n D) = slots k q n D := by
  simp [Slot, slots, Fintype.card_coe, Bounds.sparseCodes_card, Nat.mul_comm]


noncomputable def slotEquiv (k q n D : Nat) :
    Fin (slots k q n D) ≃ (Fin (2 ^ (k - q)) ⊕ (Code n D × Fin (2 ^ (k - n)))) :=
  (Fintype.equivFinOfCardEq (slot_card k q n D)).symm



noncomputable def family {k q n D : Nat} {α β : Type*}
    (ordinary : Fin (2 ^ (k - q)) → α → β)
    (exceptional : Code n D → Fin (2 ^ (k - n)) → α → β)
    (s : Fin (slots k q n D)) : α → β :=
  match slotEquiv k q n D s with
  | .inl u => ordinary u
  | .inr (code, u) => exceptional code u

@[simp] theorem family_ordinary {k q n D : Nat} {α β : Type*}
    (ordinary : Fin (2 ^ (k - q)) → α → β)
    (exceptional : Code n D → Fin (2 ^ (k - n)) → α → β)
    (u : Fin (2 ^ (k - q))) :
    family ordinary exceptional ((slotEquiv k q n D).symm (.inl u)) = ordinary u := by
  simp [family]

@[simp] theorem family_exceptional {k q n D : Nat} {α β : Type*}
    (ordinary : Fin (2 ^ (k - q)) → α → β)
    (exceptional : Code n D → Fin (2 ^ (k - n)) → α → β)
    (code : Code n D) (u : Fin (2 ^ (k - n))) :
    family ordinary exceptional ((slotEquiv k q n D).symm (.inr (code, u))) =
      exceptional code u := by
  simp [family]

def codeBit {n D : Nat} (code : Code n D) (j : Nat) : Bool :=
  if h : j < n then decide (⟨j, h⟩ ∈ code.val) else false

@[simp] theorem codeBit_fin {n D : Nat} (code : Code n D) (j : Fin n) :
    codeBit code j.val = decide (j ∈ code.val) := by
  simp [codeBit, j.isLt]

theorem code_weight {n D : Nat} (code : Code n D) :
    ((List.range n).filter (codeBit code)).length = code.val.card := by
  let l := (List.range n).filter (codeBit code)
  have hnodup : l.Nodup := List.Nodup.filter _ List.nodup_range
  have hl : l.toFinset = code.val.map Fin.valEmbedding := by
    ext j
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hj, hb⟩
      exact ⟨⟨j, hj⟩, by simpa [codeBit, hj] using hb, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, by simp [hi]⟩
  change l.length = code.val.card
  rw [← List.toFinset_card_of_nodup hnodup, hl, Finset.card_map]

theorem code_weight_le {n D : Nat} (code : Code n D) :
    ((List.range n).filter (codeBit code)).length ≤ D := by
  rw [code_weight]
  exact Bounds.mem_sparseCodes.mp code.property


theorem exists_code {n D : Nat} (bits : Nat → Bool)
    (weight : ((List.range n).filter bits).length ≤ D) :
    ∃ code : Code n D, ∀ j < n, codeBit code j = bits j := by
  let support := (Finset.univ : Finset (Fin n)).filter fun j => bits j.val
  let code : Code n support.card := ⟨support, Bounds.mem_sparseCodes.mpr le_rfl⟩
  have agree (j : Nat) (hj : j < n) : codeBit code j = bits j := by
    cases hb : bits j <;> simp [codeBit, hj, code, support, hb]
  have he : (List.range n).filter (codeBit code) = (List.range n).filter bits := by
    apply List.filter_congr
    intro j hj
    exact agree j (List.mem_range.mp hj)
  have hc : support.card ≤ D := by
    rw [← code_weight code, he]
    exact weight
  exact ⟨⟨support, Bounds.mem_sparseCodes.mpr hc⟩, agree⟩


def off {k n : Nat} (pivot : Fin n ↪ Fin k) : Finset (Fin k) :=
  ((Finset.univ : Finset (Fin n)).map pivot)ᶜ

@[simp] theorem mem_off {k n : Nat} (pivot : Fin n ↪ Fin k) (i : Fin k) :
    i ∈ off pivot ↔ ∀ j, pivot j ≠ i := by
  simp [off]

theorem off_card {k n : Nat} (pivot : Fin n ↪ Fin k) :
    (off pivot).card = k - n := by
  simp [off, Finset.card_compl]

def offEquiv {k n : Nat} (pivot : Fin n ↪ Fin k) : Fin (k - n) ≃o ↥(off pivot) :=
  (off pivot).orderIsoOfFin (off_card pivot)

def word {k : Nat} (bits : Fin k → Bool) : Fin (2 ^ k) :=
  (BitVec.ofBoolListLE (List.ofFn bits)).toFin.cast (by simp)

@[simp] theorem word_bit {k : Nat} (bits : Fin k → Bool) (i : Fin k) :
    (word bits).val.testBit i.val = bits i := by
  change (BitVec.ofBoolListLE (List.ofFn bits)).getLsbD i.val = bits i
  rw [BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt]


def seed {k n : Nat} (pivot : Fin n ↪ Fin k)
    (free : Fin (2 ^ (k - n))) : Fin (2 ^ k) :=
  word fun i =>
    if hi : i ∈ off pivot then free.val.testBit ((offEquiv pivot).symm ⟨i, hi⟩).val
    else false

theorem seed_testBit_off {k n : Nat} (pivot : Fin n ↪ Fin k)
    (free : Fin (2 ^ (k - n))) (i : Fin k) (hi : i ∈ off pivot) :
    (seed pivot free).val.testBit i.val =
      free.val.testBit ((offEquiv pivot).symm ⟨i, hi⟩).val := by
  simp only [seed, word_bit, dif_pos hi]

@[simp] theorem seed_testBit_pivot {k n : Nat} (pivot : Fin n ↪ Fin k)
    (free : Fin (2 ^ (k - n))) (j : Fin n) :
    (seed pivot free).val.testBit (pivot j).val = false := by
  have h : pivot j ∉ off pivot := fun h => (mem_off pivot _).mp h j rfl
  simp only [seed, word_bit, dif_neg h]

def encode {k n : Nat} (pivot : Fin n ↪ Fin k) (w : Fin (2 ^ k)) :
    Fin (2 ^ (k - n)) :=
  word fun j => w.val.testBit ((offEquiv pivot) j).val.val

theorem seed_encode_agrees {k n : Nat} (pivot : Fin n ↪ Fin k) (w : Fin (2 ^ k))
    (i : Fin k) (hi : ∀ j, pivot j ≠ i) :
    (seed pivot (encode pivot w)).val.testBit i.val = w.val.testBit i.val := by
  rw [seed_testBit_off pivot _ _ ((mem_off pivot i).mpr hi)]
  simp [encode]

theorem exists_seed {k n : Nat} (pivot : Fin n ↪ Fin k) (w : Fin (2 ^ k)) :
    ∃ free : Fin (2 ^ (k - n)), ∀ i : Fin k, (∀ j, pivot j ≠ i) →
      (seed pivot free).val.testBit i.val = w.val.testBit i.val :=
  ⟨encode pivot w, seed_encode_agrees pivot w⟩

@[simp] theorem encode_seed {k n : Nat} (pivot : Fin n ↪ Fin k)
    (free : Fin (2 ^ (k - n))) : encode pivot (seed pivot free) = free := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k - n
  · let i : Fin (k - n) := ⟨j, hj⟩
    change (encode pivot (seed pivot free)).val.testBit i.val = free.val.testBit i.val
    rw [encode, word_bit,
      seed_testBit_off pivot free ((offEquiv pivot) i).val ((offEquiv pivot) i).property]
    simp
  · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow ((encode pivot (seed pivot free)).isLt.trans_le hp),
      Nat.testBit_lt_two_pow (free.isLt.trans_le hp)]

end PEqualNP.Outside.L_meta_25586_aux.SlotIndex

namespace PEqualNP.Outside.L_meta_25586_aux.keypack

open PEqualNP.Outside.L_meta_25586_aux PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.Outside.L_meta_25586_aux.Eval
open PEqualNP.Outside.L_meta_25582_aux
open PEqualNP.Outside.L_meta_25586_aux.corpus

variable {n : ℕ}

def representative (k : ℕ) (base z : ℤ) : ℤ := base + (z - base) % (k : ℤ)

theorem rep_in {k : ℕ} (hk : 0 < k) (base z : ℤ) :
    base ≤ representative k base z ∧ representative k base z < base + (k : ℤ) := by
  have h₁ := Int.emod_nonneg (z - base) (by omega : (k : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos (z - base) (by omega : (0 : ℤ) < k)
  unfold representative
  omega

theorem rep_eq {k : ℕ} {base z : ℤ} (h₁ : base ≤ z) (h₂ : z < base + (k : ℤ)) :
    representative k base z = z := by
  unfold representative
  rw [Int.emod_eq_of_lt (by omega) (by omega : z - base < k)]
  omega

theorem rep_mod {k : ℕ} (base : ℤ) {a b : ℤ} (h : a ≡ b [ZMOD k]) :
    representative k base a = representative k base b := by
  unfold representative
  rw [show (a - base) % (k : ℤ) = (b - base) % (k : ℤ) from h.sub_right base]

def packPeriod (k : ℕ) (base : ℤ) (f : ℤ → BitFn n) : Word n := fun x =>
  (List.range k).foldl (fun acc (i : ℕ) => acc ||| ((f (representative k base (i : ℤ)) x).toNat <<< i)) 0

theorem pack_bound (k : ℕ) (base : ℤ) (f : ℤ → BitFn n) (x : Fin n → Bool) :
    packPeriod k base f x < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  change ((List.range k).foldl _ 0).testBit i = false
  rw [testBit_foldl_or]
  simp [show ¬ i < k by omega]

theorem pack_period {k : ℕ} (hk : 0 < k) (base : ℤ) (f : ℤ → BitFn n)
    (x : Fin n → Bool) (z : ℤ) :
    pz k (packPeriod k base f x) z = f (representative k base z) x := by
  unfold pz packPeriod
  rw [testBit_foldl_or]
  have hi := toNat_lt hk z
  simp only [hi, decide_true, Bool.true_and]
  rw [rep_mod base (show (((z % (k : ℤ)).toNat : ℕ) : ℤ) ≡ z [ZMOD k] from by
    rw [toNat_cast hk]; exact Int.mod_modEq z k)]

theorem pack_hasWord {k : ℕ} {B : Bank n} (hk : 0 < k) (base : ℤ)
    (f : ℤ → BitFn n)
    (h : ∀ z, base ≤ z → z < base + (k : ℤ) → B.Has (f z)) :
    HasWord k B (packPeriod k base f) := by
  intro z
  obtain ⟨h₁, h₂⟩ := rep_in hk base z
  change B.Has (fun x => pz k (packPeriod k base f x) z)
  simpa only [pack_period hk] using h (representative k base z) h₁ h₂

theorem pack_true {k : ℕ} (hk : 0 < k) (base : ℤ)
    (f : ℤ → BitFn n) (x : Fin n → Bool) {w : ℕ} (hw : w < 2 ^ k)
    (h : ∀ z, base ≤ z → z < base + (k : ℤ) → f z x = pz k w z) :
    packPeriod k base f x = w := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · rw [← pz_lt _ _ _ hi, ← pz_lt _ w _ hi, pack_period hk]
    obtain ⟨h₁, h₂⟩ := rep_in hk base (i : ℤ)
    rw [h _ h₁ h₂]
    apply pz_modEq
    have h := (Int.mod_modEq ((i : ℤ) - base) k).add_right base
    rw [sub_add_cancel] at h
    simpa only [representative, add_comm base] using h
  · rw [big_false (pack_bound _ _ _ _) (by omega), big_false hw (by omega)]

def recoverKey (k row start : ℕ) : ℕ := rotF k (k - 1) (start ^^^ row)

theorem recover_bound (k row start : ℕ) : recoverKey k row start < 2 ^ k :=
  rotF_lt _ _ _

theorem recover_correct {k row key : ℕ} (hk : 0 < k) (hr : row < 2 ^ k) (hw : key < 2 ^ k) :
    recoverKey k row (rowStart k row key) = key := by
  have hStart := Nat.xor_lt_two_pow (rotF_lt k 1 key) hr
  have hX := Nat.xor_lt_two_pow hStart hr
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · rw [← pz_lt _ _ _ hi, ← pz_lt _ key _ hi]
    unfold recoverKey rowStart
    rw [pz_rotkm1 hk _ hX, pz_xor, pz_xor, pz_rot1 hk _ hw]
    rw [show (i : ℤ) + 1 + -1 = i by ring]
    cases pz k row ((i : ℤ) + 1) <;> cases pz k key (i : ℤ) <;> rfl
  · rw [big_false (recover_bound _ _ _) (by omega), big_false hw (by omega)]

theorem recover_hasWord {k : ℕ} {B : Bank n} {R S : Word n} (hk : 0 < k)
    (hr : HasWord k B R) (hs : HasWord k B S)
    (br : ∀ x, R x < 2 ^ k) (bs : ∀ x, S x < 2 ^ k) :
    B.Grow (k * 4) (fun E => HasWord k E (fun x => recoverKey k (R x) (S x))) := by
  apply (xorWords hk hs hr).weaken (le_refl _)
  intro D h
  exact V37.rotAny (k - 1) hk h (fun x => Nat.xor_lt_two_pow (bs x) (br x))

end PEqualNP.Outside.L_meta_25586_aux.keypack

namespace PEqualNP.Outside.L_meta_25586_aux.coverage

open PEqualNP.Outside.L_meta_25582_aux
open PEqualNP.Outside.L_meta_25586_aux
open PEqualNP.Outside.L_meta_25586_aux.corpus
open PEqualNP.Outside.L_meta_25586_aux.cut
open PEqualNP.Outside.L_meta_25586_aux.Structural
open PEqualNP.Outside.L_meta_25586_aux.SlotIndex
open PEqualNP.Outside.L_meta_25586_aux.keypack
open PEqualNP.Outside.L_meta_25586_aux.Builder PEqualNP.Outside.L_meta_25586_aux.Eval
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

theorem rowWord_st (k r w row : ℕ) :
    Guard502.rowWord k r w row = st k row (cst k) w r := rfl

def ordinaryBase (k r q : ℕ) : ℤ := ((k - q : ℕ) : ℤ) - 2 * (r : ℤ) + 3

def consecutiveFree (p : ℤ) (q payload : ℕ) (z : ℤ) : Bool :=
  payload.testBit (z - (p + (q : ℤ))).toNat

def ordinaryStartFor (k r q payload row : ℕ) : ℤ → Bool :=
  let p := ordinaryBase k r q
  descending (solveStart (rowPub k row (cst k)) r) q p
    (clipped (p + (k : ℤ)) (consecutiveFree p q payload))

theorem ordinary_hits {k r e q n : ℕ} (hk : 4 * r + 1 ≤ k) (hq : 0 < q)
    (hr : e + q + 4 ≤ r) (hbalance : k + e + 3 = 5 * r) (hnr : n + 4 ≤ r)
    (row key : Fin (2 ^ k)) (passed : Guard502.rowWord k r key.val row.val < 2 ^ (k - (k + 1) / 2))
    (heavy : e + q ≤ cntC (adaptiveTrace k (rowPub k row.val (cst k)) (cutoff k r q)
      (rowStart k row.val key.val)) n) :
    ∃ s : Fin (2 ^ (k - q)), ∀ z : ℤ, ordinaryBase k r q ≤ z →
      z < ordinaryBase k r q + (k : ℤ) →
      ordinaryStartFor k r q s.val row.val z = pz k (rowStart k row.val key.val) z := by
  let p := ordinaryBase k r q
  let pub := rowPub k row.val (cst k)
  let start := rowStart k row.val key.val
  let trace := adaptiveTrace k pub (cutoff k r q) start
  have hcut : p + (k : ℤ) = cutoff k r q := by simp [p, ordinaryBase, cutoff]; omega
  have hqk : q ≤ k := by omega
  let s : Fin (2 ^ (k - q)) :=
    word (fun i => pz k start (p + (q : ℤ) + (i.val : ℤ)))
  refine ⟨s, ?_⟩
  refine ordinary_recovery pub r q (by omega) p (p + (k : ℤ)) (by omega)
    (pz k start) (consecutiveFree p q s.val) ?_ ?_ ?_
  · intro z hl hu
    let j : Fin (k - q) := ⟨(z - (p + (q : ℤ))).toNat, by omega⟩
    change s.val.testBit j.val = pz k start z
    have hpos : p + (q : ℤ) + (j.val : ℤ) = z := by dsimp [j]; omega
    rw [word_bit, hpos]
  · intro z hl hu
    let i : ℕ := (z + 2 * (r : ℤ) - 3).toNat
    have he : (i : ℤ) = z + 2 * (r : ℤ) - 3 := by
      dsimp [i, p, ordinaryBase] at *; omega
    have hi : i < k := by dsimp [p, ordinaryBase] at *; omega
    have hlo : k - (k + 1) / 2 ≤ i := by dsimp [p, ordinaryBase] at *; omega
    rw [← he, ← row_line (by omega) row.isLt key.isLt (cst k) (cst_lt k), pz_lt _ _ _ hi]
    rw [rowWord_st] at passed
    exact big_false passed hlo
  · intro z hl hu
    let b : ℕ := (z - p).toNat
    have hb : b < q := by dsimp [b]; omega
    have hindex : ((k - q : ℕ) : ℤ) + (b : ℤ) = z + 2 * (r : ℤ) - 3 := by
      dsimp [b, p, ordinaryBase] at *; omega
    have h := ordinary_shared hqk hbalance hnr pub trace start
      (fun j _ => adaptiveTrace_realizes k pub (cutoff k r q) start j) heavy b hb
    rw [hindex] at h
    rw [hcut]
    exact h

def codePivot (k n : ℕ) (cut : ℤ) (cb : ℕ → Bool) (hn : 0 < n) (hk : 5 * n + 15 ≤ k) :
    Fin n ↪ Fin k where
  toFun j := ⟨((ldZ cut (cntC cb) j.val) % (k : ℤ)).toNat, toNat_lt (by omega) _⟩
  inj' := fun _ _ h => guard_pivot_residues_injective k n cut cb hn hk (congrArg Fin.val h)

noncomputable def exceptionalStartFor (k n d : ℕ) (pub : ℕ → ℤ → Bool) (cut : ℤ)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k)
    (code : Code n d) (free : Fin (2 ^ (k - n))) : Fin (2 ^ k) :=
  let cb := codeBit code
  let pivot := codePivot k n cut cb hn hk
  Classical.choose (complete82 k n hk pub cut (cntC cb) (cntC_mono cb) cb (seed pivot free)).exists

theorem exceptionalStart_realizes (k n d : ℕ) (pub : ℕ → ℤ → Bool) (cut : ℤ)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k)
    (code : Code n d) (free : Fin (2 ^ (k - n))) :
    (∀ j < n, grd k pub cut (cntC (codeBit code)) j
      (exceptionalStartFor k n d pub cut hn hk code free).val = codeBit code j) ∧
    ∀ b < k, (∀ j < n, ((ldZ cut (cntC (codeBit code)) j) % (k : ℤ)).toNat ≠ b) →
      (exceptionalStartFor k n d pub cut hn hk code free).val.testBit b =
      (seed (codePivot k n cut (codeBit code) hn hk) free).val.testBit b := by
  dsimp only [exceptionalStartFor]
  exact Classical.choose_spec (complete82 k n hk pub cut (cntC (codeBit code))
    (cntC_mono (codeBit code)) (codeBit code)
    (seed (codePivot k n cut (codeBit code) hn hk) free)).exists

private theorem count_agree {n : ℕ} {a b : ℕ → Bool} (h : ∀ j < n, a j = b j) :
    ∀ j ≤ n, cntC a j = cntC b j := by
  intro j
  induction j with
  | zero => simp [cntC]
  | succ j ih =>
    intro hj
    simp only [cntC, ih (by omega : j ≤ n), h j (by omega : j < n)]

theorem exceptional_hits {k n d : ℕ} (pub : ℕ → ℤ → Bool) (cut : ℤ)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k)
    (start : Fin (2 ^ k)) (low : cntC (adaptiveTrace k pub cut start.val) n ≤ d) :
    ∃ (code : Code n d) (free : Fin (2 ^ (k - n))),
      exceptionalStartFor k n d pub cut hn hk code free = start := by
  let trace := adaptiveTrace k pub cut start.val
  have hlow : ((List.range n).filter trace).length ≤ d := by
    rw [cntC_list]
    exact low
  obtain ⟨code, he⟩ := exists_code trace hlow
  let cb := codeBit code
  let pivot := codePivot k n cut cb hn hk
  let free := encode pivot start
  refine ⟨code, free, ?_⟩
  let Q := fun w : Fin (2^k) =>
    (∀ j < n, grd k pub cut (cntC cb) j w.val = cb j) ∧
    ∀ b < k, (∀ j < n, ((ldZ cut (cntC cb) j) % (k : ℤ)).toNat ≠ b) →
      w.val.testBit b = (seed pivot free).val.testBit b
  have hu : ∃! w, Q w := complete82 k n hk pub cut (cntC cb) (cntC_mono cb) cb _
  apply hu.unique (exceptionalStart_realizes k n d pub cut hn hk code free)
  constructor
  · intro j hj
    have hc := count_agree he j (by omega)
    change cntC cb j = cntC trace j at hc
    change grd k pub cut (cntC cb) j start.val = cb j
    unfold grd
    rw [show plZ cut (cntC cb) j = plZ cut (cntC trace) j by simp only [plZ, hc]]
    exact (adaptiveTrace_realizes k pub cut start.val j).trans (he j hj).symm
  · intro b hb hd
    exact (seed_encode_agrees pivot start ⟨b, hb⟩
      (fun j h => hd j.val j.isLt (congrArg Fin.val h))).symm


def ordinaryKeyFor (k r q : ℕ) (s : Fin (2 ^ (k - q))) (row : Fin (2 ^ k)) :
    Fin (2 ^ k) :=
  let start := packPeriod k (ordinaryBase k r q)
    (fun z (_ : Fin 0 → Bool) => ordinaryStartFor k r q s.val row.val z) Fin.elim0
  ⟨recoverKey k row.val start, recover_bound k row.val start⟩

noncomputable def exceptionalKeyFor (k r q n d : ℕ) (hn : 0 < n) (hk : 5 * n + 15 ≤ k)
    (code : Code n d) (free : Fin (2 ^ (k - n))) (row : Fin (2 ^ k)) : Fin (2 ^ k) :=
  let start := exceptionalStartFor k n d (rowPub k row.val (cst k)) (cutoff k r q) hn hk code free
  ⟨recoverKey k row.val start.val, recover_bound k row.val start.val⟩

noncomputable def unifiedKey (k r q n d : ℕ) (hn : 0 < n) (hk : 5 * n + 15 ≤ k)
    (s : Fin (slots k q n d)) (row : Fin (2 ^ k)) : Fin (2 ^ k) :=
  match slotEquiv k q n d s with
  | Sum.inl ordinary => ordinaryKeyFor k r q ordinary row
  | Sum.inr (code, free) => exceptionalKeyFor k r q n d hn hk code free row

theorem unified_covers {k r e q n : ℕ} (hk : 4 * r + 1 ≤ k) (hq : 0 < q)
    (hr : e + q + 4 ≤ r) (hbalance : k + e + 3 = 5 * r) (hnr : n + 4 ≤ r)
    (hn : 0 < n) (hwidth : 5 * n + 15 ≤ k)
    (row key : Fin (2 ^ k)) (passed : Guard502.rowWord k r key.val row.val < 2 ^ (k - (k + 1) / 2)) :
    ∃ s, unifiedKey k r q n (e + q - 1) hn hwidth s row = key := by
  let d := e + q - 1
  let start : Fin (2 ^ k) := ⟨rowStart k row.val key.val, Nat.xor_lt_two_pow (rotF_lt _ _ _) row.isLt⟩
  let pub := rowPub k row.val (cst k)
  let equiv := slotEquiv k q n d
  let trace := adaptiveTrace k pub (cutoff k r q) start.val
  by_cases hheavy : e + q ≤ cntC trace n
  · obtain ⟨payload, hm⟩ := ordinary_hits hk hq hr hbalance hnr row key passed hheavy
    refine ⟨equiv.symm (Sum.inl payload), ?_⟩
    unfold unifiedKey
    change (match equiv (equiv.symm (Sum.inl payload)) with
      | Sum.inl w => ordinaryKeyFor k r q w row
      | Sum.inr (c, f) => exceptionalKeyFor k r q n d hn hwidth c f row) = key
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    unfold ordinaryKeyFor
    change recoverKey k row.val
      (packPeriod k (ordinaryBase k r q)
        (fun z (_ : Fin 0 → Bool) => ordinaryStartFor k r q payload.val row.val z) Fin.elim0) = key.val
    rw [pack_true (by omega : 0 < k) _ _ _ start.isLt hm]
    exact recover_correct (by omega) row.isLt key.isLt
  · have hlo : cntC trace n ≤ d := by dsimp [d]; omega
    obtain ⟨code, free, hfound⟩ := exceptional_hits pub (cutoff k r q) hn hwidth start hlo
    refine ⟨equiv.symm (Sum.inr (code, free)), ?_⟩
    unfold unifiedKey
    change (match equiv (equiv.symm (Sum.inr (code, free))) with
      | Sum.inl w => ordinaryKeyFor k r q w row
      | Sum.inr (c, f) => exceptionalKeyFor k r q n d hn hwidth c f row) = key
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    unfold exceptionalKeyFor
    change recoverKey k row.val (exceptionalStartFor k n d pub (cutoff k r q) hn hwidth code free).val = key.val
    rw [hfound]
    exact recover_correct (by omega) row.isLt key.isLt

theorem cover_to_circuit {k r e q n : ℕ} (hk : 4 * r + 1 ≤ k) (hq : 0 < q)
    (hr : e + q + 4 ≤ r) (hbalance : k + e + 3 = 5 * r) (hnr : n + 4 ≤ r)
    (hn : 0 < n) (hwidth : 5 * n + 15 ≤ k)
    (makeOrdinary : ∀ (B : Bank (k + k)) (s : Fin (2 ^ (k - q))),
      (Bank.empty (k + k)).Ext B → B.Has (fun _ => false) →
      B.Grow (192 * (k + 1) * (r + 1))
        (fun E => HasWord k E (fun x => (ordinaryKeyFor k r q s (rowFin k x)).val)))
    (makeExceptional : ∀ (B : Bank (k + k)) (code : Code n (e + q - 1)) (free : Fin (2 ^ (k - n))),
      (Bank.empty (k + k)).Ext B → B.Has (fun _ => false) →
      B.Grow (192 * (k + 1) * (r + 1))
        (fun E => HasWord k E (fun x =>
          (exceptionalKeyFor k r q n (e + q - 1) hn hwidth code free (rowFin k x)).val))) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (k + k) C ∧
      C.size ≤ 256 * (k + 1) * (r + 1) * slots k q n (e + q - 1) ∧
      ∀ x, C.eval (List.ofFn x) = (List.range (2 ^ k)).any (fun w => accept k r w x) := by
  let d := e + q - 1
  let keyAt := unifiedKey k r q n d hn hwidth
  have hk0 : 0 < k := by omega
  have eachSlot (B : Bank (k + k)) (s : Fin (slots k q n d))
      (ext : (Bank.empty (k + k)).Ext B) (zero : B.Has (fun _ => false)) :
      B.Grow (192 * (k + 1) * (r + 1)) (fun E => HasWord k E (slotWord keyAt s)) := by
    rcases h : slotEquiv k q n d s with payload | ⟨code, free⟩
    · have eq : slotWord keyAt s = fun x => (ordinaryKeyFor k r q payload (rowFin k x)).val := by
        funext x
        change (unifiedKey k r q n d hn hwidth s (rowFin k x)).val = _
        unfold unifiedKey
        rw [h]
      rw [eq]
      exact makeOrdinary B payload ext zero
    · have eq : slotWord keyAt s = fun x =>
          (exceptionalKeyFor k r q n d hn hwidth code free (rowFin k x)).val := by
        funext x
        change (unifiedKey k r q n d hn hwidth s (rowFin k x)).val = _
        unfold unifiedKey
        rw [h]
      rw [eq]
      exact makeExceptional B code free ext zero
  have h := buildShared k r (slots k q n d) (192 * (k + 1) * (r + 1))
    hk0 (slots_pos k q n d) keyAt (unified_covers hk hq hr hbalance hnr hn hwidth) eachSlot
  rw [show slots k q n d * (192 * (k + 1) * (r + 1) + 64 * (k + 1) * (r + 1)) =
    256 * (k + 1) * (r + 1) * slots k q n d by ring] at h
  exact h

end PEqualNP.Outside.L_meta_25586_aux.coverage

namespace PEqualNP.Outside.L_meta_25586_aux.grid

open PEqualNP.Outside.L_meta_25586_aux PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.Outside.L_meta_25586_aux.Builder.Bank
open PEqualNP.Outside.L_meta_25582_aux

variable {n : ℕ}

theorem growPrefix (B : Bank n) (width cost : ℕ) (f : ℕ → BitFn n)
    (emit : ∀ D, B.Ext D → ∀ i < width, (∀ j < i, D.Has (f j)) →
      D.Grow cost (fun E => E.Has (f i))) :
    B.Grow (width * cost) (fun D => ∀ i < width, D.Has (f i)) := by
  induction width with
  | zero =>
    simpa using Grow.pure B (p := fun D => ∀ i < 0, D.Has (f i)) (by simp)
  | succ w ih =>
    have h := ih (fun D e i hi p => emit D e i (by omega) p)
    have h' := h.bind (b := cost) (q := fun D => ∀ i < w + 1, D.Has (f i))
      (fun D e p => by
        obtain ⟨E, e', c, hnew⟩ := emit D e w (by omega) p
        refine ⟨E, e', c, ?_⟩
        intro i hi
        by_cases he : i = w
        · simpa [he] using hnew
        · exact e' (p i (by omega)))
    simpa only [Nat.succ_mul] using h'

private theorem rank_lt {width height c s : ℕ} (hc : c < width) (hs : s < height) :
    c * height + s < width * height := by
  calc
    c * height + s < c * height + height := by omega
    _ = (c + 1) * height := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ width * height := Nat.mul_le_mul_right _ (by omega)

private theorem rank_lt_rank {height c s c' s' : ℕ} (hs' : s' < height)
    (h : c' < c ∨ c' = c ∧ s' < s) :
    c' * height + s' < c * height + s := by
  rcases h with h | ⟨rfl, h⟩
  · calc
      c' * height + s' < (c' + 1) * height := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ c * height := Nat.mul_le_mul_right _ (by omega)
      _ ≤ c * height + s := by omega
  · omega

private theorem decode_rank {height c j : ℕ} (hh : 0 < height) (hj : j < height) :
    (c * height + j) / height = c ∧ (c * height + j) % height = j := by
  constructor
  · rw [Nat.add_comm (c * height), Nat.mul_comm c height, Nat.add_mul_div_left _ _ hh, Nat.div_eq_of_lt hj]
    simp
  · rw [Nat.add_comm (c * height), Nat.mul_comm c height, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]


theorem growRanking (B : Bank n) (width height cost : ℕ) (hh : 0 < height)
    (cell : ℕ → ℕ → BitFn n)
    (emit : ∀ D, B.Ext D → ∀ c < width, ∀ h < height,
      (∀ c' < width, ∀ h' < height, c' < c ∨ c' = c ∧ h' < h → D.Has (cell c' h')) →
      D.Grow cost (fun E => E.Has (cell c h))) :
    B.Grow (width * height * cost) (fun D => ∀ c < width, ∀ h < height, D.Has (cell c h)) := by
  let cells : ℕ → BitFn n := fun i => cell (i / height) (i % height)
  apply (growPrefix B (width * height) cost cells ?_).weaken (le_refl _)
  · intro D h c hc j hj
    have got := h (c * height + j) (rank_lt hc hj)
    simpa only [cells, (decode_rank hh hj).1, (decode_rank hh hj).2] using got
  · intro D ext i hi prev
    have hc : i / height < width := (Nat.div_lt_iff_lt_mul hh).2 hi
    have hs : i % height < height := Nat.mod_lt _ hh
    refine emit D ext (i / height) hc (i % height) hs ?_
    intro c hc' t ht hprior
    have hrank := rank_lt_rank (s := i % height) (c := i / height) ht hprior
    rw [Nat.mul_comm (i / height), Nat.div_add_mod] at hrank
    have got := prev (c * height + t) hrank
    simpa only [cells, (decode_rank hh ht).1, (decode_rank hh ht).2] using got

def xor3Fn (a b c : BitFn n) : BitFn n := fun x => xor (xor (a x) (b x)) (c x)

theorem xor3 {B : Bank n} {a b c : BitFn n} (ha : B.Has a) (hb : B.Has b) (hc : B.Has c) :
    B.Grow 8 (fun D => D.Has (xor3Fn a b c)) := by
  apply (Bank.xor2 ha hb).bind (b := 4)
  intro D ext hab
  exact Bank.xor2 hab (ext hc)

def preFn (a b c d e : BitFn n) : BitFn n := fun x =>
  xor (xor3Fn a b c x) (!(xor3Fn b c d x) && xor3Fn c d e x)

theorem preCell {B : Bank n} {a b c d e : BitFn n}
    (ha : B.Has a) (hb : B.Has b) (hc : B.Has c) (hd : B.Has d) (he : B.Has e) :
    B.Grow 30 (fun D => D.Has (preFn a b c d e)) := by
  apply (xor3 ha hb hc).bind (b := 22)
  intro B1 e1 h1
  apply (xor3 (e1 hb) (e1 hc) (e1 hd)).bind (b := 14)
  intro B2 e2 h2
  apply (xor3 (e2 (e1 hc)) (e2 (e1 hd)) (e2 (e1 he))).bind (b := 6)
  intro B3 e3 h3
  exact Eval.chiBit (e3 (e2 h1)) (e3 h2) h3

def stateFn (a b c d e inj pub : BitFn n) : BitFn n := fun x =>
  xor (xor (preFn a b c d e x) (inj x)) (pub x)

theorem stateCell {B : Bank n} {a b c d e inj pub : BitFn n}
    (ha : B.Has a) (hb : B.Has b) (hc : B.Has c) (hd : B.Has d) (he : B.Has e)
    (hi : B.Has inj) (hp : B.Has pub) :
    B.Grow 38 (fun D => D.Has (stateFn a b c d e inj pub)) := by
  apply (preCell ha hb hc hd he).bind (b := 8)
  intro D ext hpre
  exact xor3 hpre (ext hi) (ext hp)

theorem preFn_line (prev : (Fin n → Bool) → ℤ → Bool) (z : ℤ) :
    preFn (fun x => prev x (z-1)) (fun x => prev x z) (fun x => prev x (z+1))
      (fun x => prev x (z+2)) (fun x => prev x (z+3)) =
      (fun x => befZ (prev x) z) := by
  funext x
  rw [befZ_eq]
  rfl

end PEqualNP.Outside.L_meta_25586_aux.grid

namespace PEqualNP.Outside.L_meta_25586_aux.Window

open PEqualNP.Outside.L_meta_25582_aux
open PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.Outside.L_meta_25586_aux.grid

abbrev Input (n : Nat) := Fin n → Bool
def valid (L U : Int) (t : Nat) (z : Int) : Prop :=
  L ≤ z + loZ t ∧ z + 3*(t : Int) ≤ U

instance (L U : Int) (t : Nat) (z : Int) : Decidable (valid L U t z) :=
  inferInstanceAs (Decidable (_ ∧ _))

def windowState {n : Nat} (pub : Input n → Nat → Int → Bool)
    (start : Input n → Int → Bool) (t : Nat) (z : Int) : BitFn n :=
  fun x => stZ (pub x) (start x) t z

theorem lo_nonpos (t : Nat) : loZ t ≤ 0 := by
  unfold loZ
  split <;> omega

theorem rank_neighbor (z j : Int) (t : Nat) (hj : -1 ≤ j) :
    z + loZ (t+1) ≤ z+j+loZ t := by
  have := (loZ_succ t).1
  omega

theorem rank_inj (z : Int) (t : Nat) :
    z+loZ (t+1) ≤ z+1-2*(t : Int) := by
  have := (loZ_succ t).2
  omega



theorem growWindow {n : Nat} (B : Bank n) (L U : Int) (H cost pubCost : Nat)
    (hH : 0 < H) (hcost : pubCost + 38 ≤ cost)
    (pad : BitFn n) (hpad : B.Has pad)
    (pub : Input n → Nat → Int → Bool) (start : Input n → Int → Bool)
    (hpub : ∀ D, B.Ext D → ∀ t z, D.Grow pubCost (fun E => E.Has (fun x => pub x t z)))
    (hbase : ∀ D, B.Ext D → ∀ p : Int, L ≤ p → p ≤ U →
      (∀ t < H, ∀ z, valid L U t z → p < z + loZ t → D.Has (windowState pub start t z)) →
      D.Grow cost (fun E => E.Has (fun x => start x p))) :
    B.Grow ((U-L+1).toNat * H * cost) (fun E =>
      ∀ t < H, ∀ z, valid L U t z → E.Has (windowState pub start t z)) := by
  let W := (U-L+1).toNat
  let zAt := fun (c t : Nat) => U-(c : Int)-loZ t
  let cell := fun (c t : Nat) =>
    if valid L U t (zAt c t) then windowState pub start t (zAt c t) else pad
  have address (t : Nat) (z : Int) (hv : valid L U t z) :
      ∃ c < W, zAt c t = z ∧ (c : Int) = U-(z+loZ t) := by
    obtain ⟨hl,hu⟩ := hv
    have hn := lo_nonpos t
    refine ⟨(U-(z+loZ t)).toNat, ?_, ?_, ?_⟩ <;> (try dsimp [W,zAt]) <;> omega
  apply (growRanking B W H cost hH cell ?_).weaken (le_refl _)
  · intro E he t ht z hv
    obtain ⟨c,hc,heq,_⟩ := address t z hv
    simpa only [cell, heq, if_pos hv] using he c hc t ht
  · intro D ext c hc t ht prior
    let z := zAt c t
    by_cases hv : valid L U t z
    · have earlier (s : Nat) (hs : s < H) (a : Int) (ha : valid L U s a)
          (hrank : z+loZ t < a+loZ s ∨ z+loZ t = a+loZ s ∧ s<t) :
          D.Has (windowState pub start s a) := by
        obtain ⟨cc,hcc,hpos,hval⟩ := address s a ha
        have hvv : z + loZ t = U-(c : Int) := by dsimp [z,zAt]; omega
        have how : cc<c ∨ cc=c ∧ s<t := by omega
        simpa only [cell, hpos, if_pos ha] using prior cc hcc s hs how
      change D.Grow cost (fun E => E.Has (if valid L U t z then windowState pub start t z else pad))
      rw [if_pos hv]
      cases t with
      | zero =>
        have h0 : loZ 0 = 0 := rfl
        have hL : L ≤ z := by have := hv.1; omega
        have hU : z ≤ U := by have := hv.2; omega
        exact hbase D ext z hL hU (fun s hs a ha hr => earlier s hs a ha (Or.inl (by omega)))
      | succ t =>
        have prev (j : Int) (hj : -1 ≤ j) (hj' : j ≤ 3) :
            D.Has (windowState pub start t (z+j)) := by
          have hL := hv.1
          have hU := hv.2
          have hrank := rank_neighbor z j t hj
          apply earlier t (by omega) (z+j) ⟨by omega, by omega⟩
          omega
        have initial : D.Has (fun x => start x (z+1-2*(t : Int))) := by
          have hL := hv.1
          have hU := hv.2
          have hi := rank_inj z t
          have h0 : loZ 0 = 0 := rfl
          exact earlier 0 hH _ ⟨by omega, by omega⟩ (by omega)
        have hg := (hpub D ext (t+1) z).bind (b := 38)
          (q := fun E => E.Has (windowState pub start (t+1) z)) (by
            intro E ext' hp
            have hm := ext' (prev (-1) (by omega) (by omega))
            have h1 := ext' (prev 0 (by omega) (by omega))
            rw [Int.add_neg_one] at hm
            simp only [Int.add_zero] at h1
            have ss := stateCell hm h1 (ext' (prev 1 (by omega) (by omega)))
              (ext' (prev 2 (by omega) (by omega))) (ext' (prev 3 (by omega) (by omega)))
              (ext' initial) hp
            have eqf : stateFn (windowState pub start t (z-1)) (windowState pub start t z)
                (windowState pub start t (z+1)) (windowState pub start t (z+2))
                (windowState pub start t (z+3)) (fun x => start x (z+1-2*(t : Int)))
                (fun x => pub x (t+1) z) = windowState pub start (t+1) z := by
              funext x
              simp only [stateFn, preFn, xor3Fn, windowState, stZ_succ, befZ_eq]
            rwa [eqf] at ss)
        exact hg.weaken hcost (fun _ h => h)
    · change D.Grow cost (fun E => E.Has (if valid L U t z then windowState pub start t z else pad))
      rw [if_neg hv]
      exact (Bank.Grow.pure D (p := fun E => E.Has pad) (ext hpad)).weaken (Nat.zero_le _) (fun _ h => h)

end PEqualNP.Outside.L_meta_25586_aux.Window

namespace PEqualNP.Outside.L_meta_25586_aux.OrdinaryCircuit

open PEqualNP.Outside.L_meta_25582_aux
open PEqualNP.Outside.L_meta_25586_aux PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.Outside.L_meta_25586_aux.Builder.Bank
open PEqualNP.Outside.L_meta_25586_aux.grid
open PEqualNP.Outside.L_meta_25586_aux.Eval
open PEqualNP.Outside.L_meta_25586_aux.keypack
open PEqualNP.Outside.L_meta_25586_aux.Structural
open PEqualNP.Outside.L_meta_25586_aux.Window



def rowPublicAt (k row t : Nat) (z : Int) : Bool :=
  PEqualNP.Outside.L_meta_25586_aux.corpus.rowPub k row (cst k) t z

theorem rowPublicAt_eq_rowPub (k row : Nat) :
    rowPublicAt k row = PEqualNP.Outside.L_meta_25586_aux.corpus.rowPub k row (cst k) := rfl

def rowPublic (k : Nat) (x : NamesIn k) : Nat → Int → Bool :=
  rowPublicAt k (Name.row k x)

theorem emitPublic {k : Nat} (hk : 0 < k) {B : Bank (k + k)}
    (ext : (Bank.empty (k + k)).Ext B) (t : Nat) (z : Int) :
    B.Grow 1 (fun E => E.Has (fun x => rowPublic k x t z)) := by
  unfold rowPublic rowPublicAt PEqualNP.Outside.L_meta_25586_aux.corpus.rowPub
  exact Bank.xorConst (ext (Name.nameSig hk (fun j : Fin k => Fin.castAdd k j) _)) _


def freeBits (p : Int) (q payload : Nat) (z : Int) : Bool :=
  payload.testBit (z - (p + (q : Int))).toNat


def ordinaryStartAt (k r q : Nat) (p : Int) (payload row : Nat) (z : Int) : Bool :=
  descending (solveStart (rowPublicAt k row) r) q p
    (clipped (p + (k : Int)) (freeBits p q payload)) z

def ordinaryStart (k r q : Nat) (p : Int) (payload : Nat) (x : NamesIn k) : Int → Bool :=
  ordinaryStartAt k r q p payload (Name.row k x)

def ordinaryWordAt (k r q : Nat) (p : Int) (payload row : Nat) : Nat :=
  recoverKey k row (packPeriod k p (fun z (_ : Fin 0 → Bool) =>
    ordinaryStartAt k r q p payload row z) (fun i => i.elim0))

theorem ordinaryWord_bound (k r q : Nat) (p : Int) (payload row : Nat) :
    ordinaryWordAt k r q p payload row < 2 ^ k := recover_bound _ _ _

def ordinaryFin (k r q : Nat) (p : Int) (payload : Nat) (row : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨ordinaryWordAt k r q p payload row.val, ordinaryWord_bound k r q p payload row.val⟩

theorem ordinaryStart_outside (k r q : Nat) (p : Int) (payload : Nat)
    (x : NamesIn k) (z : Int) (h : p + (q : Int) ≤ z) :
    ordinaryStart k r q p payload x z = clipped (p + (k : Int)) (freeBits p q payload) z :=
  descending_outside _ _ _ _ _ (Or.inr h)

theorem ordinaryStart_equation (k r q : Nat) (hr : 5 ≤ r) (p : Int) (payload : Nat)
    (x : NamesIn k) (z : Int) (hl : p ≤ z) (hu : z < p + (q : Int)) :
    ordinaryStart k r q p payload x z =
      solveStart (rowPublic k x) r (ordinaryStart k r q p payload x) z := by
  unfold ordinaryStart ordinaryStartAt
  exact descending_equation _ (solveStart_strict _ r hr) q p _ z hl hu

private theorem last_lo (r : Nat) (hr : 5 ≤ r) :
    loZ (r - 1) = -2 * (r : Int) + 5 := by
  unfold loZ
  rw [ite_eq_right (by omega)]
  omega




theorem emitOrdinaryStart {k : Nat} (r q : Nat) (p : Int) (payload : Nat)
    (hk : 0 < k) (hr : 5 ≤ r) (hwidth : k ≤ q + 5 * r - 3)
    (B : Bank (k + k)) (inputWires : (Bank.empty (k + k)).Ext B)
    (hasFalse : B.Has (fun _ => false)) :
    B.Grow (1 + (q + 5 * r - 3) * r * 39) (fun D => ∀ z : Int,
      p ≤ z → z < p + (k : Int) → D.Has (fun x => ordinaryStart k r q p payload x z)) := by
  let top : Int := p + (q : Int) + 5 * (r : Int) - 4
  let start := ordinaryStart k r q p payload
  have costWidth : (top - p + 1).toNat = q + 5 * r - 3 := by dsimp [top]; omega
  apply (B.const true).bind (b := (q + 5 * r - 3) * r * 39)
  intro D ext hasTrue
  have oneBase (E : Bank (k + k)) (ed : D.Ext E) (s : Int) (hs : p ≤ s) (_ : s ≤ top)
      (earlier : ∀ t < r, ∀ z, valid p top t z → s < z + loZ t →
        E.Has (windowState (rowPublic k) start t z)) :
      E.Grow 39 (fun F => F.Has (fun x => start x s)) := by
    by_cases small : s < p + (q : Int)
    · let z := s + 2 * (r : Int) - 3
      have get (j : Int) (hl : -1 ≤ j) (hu : j ≤ 3) :
          E.Has (windowState (rowPublic k) start (r - 1) (z + j)) := by
        have lo := last_lo r hr
        apply earlier (r - 1) (by omega) (z + j)
        · dsimp [valid, z, top]
          omega
        · dsimp [z]
          omega
      have p0 := get (-1) (by omega) (by omega)
      have p1 := get 0 (by omega) (by omega)
      have p2 := get 1 (by omega) (by omega)
      have p3 := get 2 (by omega) (by omega)
      have p4 := get 3 (by omega) (by omega)
      rw [Int.add_neg_one] at p0
      simp only [Int.add_zero] at p1
      have pre := preCell p0 p1 p2 p3 p4
      have make := pre.bind (b := 5)
        (q := fun F => F.Has (fun x => start x s)) (by
          intro F ef hpre
          apply (emitPublic hk (fun h => ef (ed (ext (inputWires h)))) r z).bind (b := 4)
          intro G ge hpub
          have out := Bank.xor2 (ge hpre) hpub
          have eqn : (fun x => xor
                (preFn (windowState (rowPublic k) start (r-1) (z-1))
                    (windowState (rowPublic k) start (r-1) z)
                    (windowState (rowPublic k) start (r-1) (z+1))
                    (windowState (rowPublic k) start (r-1) (z+2))
                    (windowState (rowPublic k) start (r-1) (z+3)) x)
                (rowPublic k x r z)) = fun x => start x s := by
            funext x
            have eqStart : start x s = solveStart (rowPublic k x) r (start x) s :=
              ordinaryStart_equation k r q hr p payload x s hs small
            rw [eqStart]
            rw [show preFn (windowState (rowPublic k) start (r-1) (z-1))
                    (windowState (rowPublic k) start (r-1) z)
                    (windowState (rowPublic k) start (r-1) (z+1))
                    (windowState (rowPublic k) start (r-1) (z+2))
                    (windowState (rowPublic k) start (r-1) (z+3)) =
                (fun x => befZ (stZ (rowPublic k x) (start x) (r-1)) z) from
                preFn_line (fun x => stZ (rowPublic k x) (start x) (r-1)) z]
            rfl
          simpa only [eqn] using out)
      exact make.weaken (by decide) (fun _ h => h)
    · let value := clipped (p + (k : Int)) (freeBits p q payload) s
      have eqn : (fun x => start x s) = fun _ => value := by
        funext x
        exact ordinaryStart_outside k r q p payload x s (by omega)
      have hasValue : E.Has (fun (_ : NamesIn k) => value) := by
        cases h : value
        · simpa only [h] using ed (ext hasFalse)
        · simpa only [h] using ed hasTrue
      exact (Grow.pure E (eqn.symm ▸ hasValue)).weaken (by decide) (fun _ h => h)
  have built := growWindow D p top r 39 1 (by omega) (by decide) (fun _ => false)
    (ext hasFalse) (rowPublic k) start
    (fun E ed t z => emitPublic hk (fun h => ed (ext (inputWires h))) t z) oneBase
  rw [costWidth] at built
  apply built.weaken (le_refl _)
  intro E seen z hl hu
  have hp : valid p top 0 z := by
    have h0 : loZ 0 = 0 := rfl
    dsimp [valid, top]
    omega
  change E.Has (windowState (rowPublic k) start 0 z)
  exact seen 0 (by omega) z hp



theorem emitOrdinaryKey {k : Nat} (r q : Nat) (p : Int) (payload : Nat)
    (hk : 0 < k) (hr : 5 ≤ r) (hwidth : k ≤ q + 5 * r - 3)
    (B : Bank (k + k)) (inputWires : (Bank.empty (k + k)).Ext B)
    (hasFalse : B.Has (fun _ => false)) :
    B.Grow (1 + (q + 5 * r - 3) * r * 39 + k * 4)
      (fun D => HasWord k D (fun x => ordinaryWordAt k r q p payload (Name.row k x))) := by
  apply (emitOrdinaryStart r q p payload hk hr hwidth B inputWires hasFalse).bind (b := k * 4)
  intro D ext got
  have hs := pack_hasWord hk p (fun z x => ordinaryStart k r q p payload x z) got
  have row (j : Int) := ext (inputWires (Name.nameSig hk (fun i : Fin k => Fin.castAdd k i) j))
  exact recover_hasWord (S := packPeriod k p (fun z x => ordinaryStart k r q p payload x z))
    hk row hs (Name.nameLt _) (fun x => pack_bound k p _ x)



theorem ordinaryKey_cost (k r e q : Nat) (hk : 4 * r + 1 ≤ k)
    (he : k + e + 3 = 5 * r) (hr : e + q + 4 ≤ r) :
    1 + (q + 5 * r - 3) * r * 39 + k * 4 ≤ 80 * (k + 1) * (r + 1) := by
  have hwidth : q + 5 * r - 3 ≤ 2 * k := by omega
  calc
    _ ≤ 1 + (2 * k) * r * 39 + k * 4 :=
      Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right 39 (Nat.mul_le_mul_right r hwidth)) 1) _
    _ ≤ _ := by nlinarith [Nat.zero_le (k * r)]



theorem makeOrdinarySlot (k r e q : Nat) (p : Int) (payload : Nat)
    (hq : 0 < q) (hk : 4 * r + 1 ≤ k)
    (he : k + e + 3 = 5 * r) (hr : e + q + 4 ≤ r)
    (B : Bank (k + k)) (ext : (Bank.empty (k + k)).Ext B)
    (hasFalse : B.Has (fun _ => false)) :
    B.Grow (80 * (k + 1) * (r + 1)) (fun D =>
      HasWord k D (fun x => (ordinaryFin k r q p payload (rowFin k x)).val)) := by
  exact (emitOrdinaryKey r q p payload (by omega) (by omega) (by omega) B ext hasFalse).weaken
    (ordinaryKey_cost k r e q hk he hr) (fun _ h => h)


end PEqualNP.Outside.L_meta_25586_aux.OrdinaryCircuit

namespace PEqualNP.Outside.L_meta_25586_aux.exception

open PEqualNP.Outside.L_meta_25582_aux PEqualNP.Outside.L_meta_25586_aux.cut
open PEqualNP.Outside.L_meta_25586_aux.grid PEqualNP.Outside.L_meta_25586_aux.Window
open PEqualNP.Outside.L_meta_25586_aux.Builder PEqualNP.Outside.L_meta_25586_aux.Builder.Bank

variable {inputs : Nat}

private theorem xorPivot {D : Bank inputs} {a b c d : BitFn inputs}
    (ha : D.Has a) (hb : D.Has b) (hc : D.Has c) (hd : D.Has d) (code : Bool) :
    D.Grow 13 (fun E => E.Has (fun x =>
      xor (xor (xor (xor (a x) code) (b x)) (c x)) (d x))) := by
  apply (xorConst ha code).bind (b := 12)
  intro E ext h
  apply (xor2 h (ext hb)).bind (b := 8)
  intro F ext' h'
  exact xor3 h' (ext' (ext hc)) (ext' (ext hd))

private theorem pivotWire (B D : Bank inputs) (k r n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k) (hr : n + 4 ≤ r)
    (pub : Input inputs → Nat → Int → Bool) (start : Input inputs → Int → Bool)
    (pubWire : ∀ E, B.Ext E → ∀ s z, E.Grow 1 (fun F => F.Has (fun x => pub x s z)))
    (ext : B.Ext D) (j : Nat) (hj : j < n)
    (realizes : ∀ x, liftedGuard (pub x) (start x) cut (cntC cb) j = cb j)
    (reads : ∀ t < r+1, ∀ z,
      valid (ldZ cut (cntC cb) (n-1)) (ldZ cut (cntC cb) (n-1) + (k : Int) - 1) t z →
      ldZ cut (cntC cb) j < z + loZ t → D.Has (windowState pub start t z)) :
    D.Grow 48 (fun E => E.Has (fun x => start x (ldZ cut (cntC cb) j))) := by
  let z := plZ cut (cntC cb) j
  have prev (d : Int) (h0 : -1 ≤ d) (h1 : d ≤ 3) :
      D.Has (windowState pub start (3+j) (z+d)) := by
    obtain ⟨hp,hl,hu⟩ := guard_pre_cell k n cut cb hn hk hj d h0 h1
    exact reads (3+j) (by omega) (z+d) ⟨hl,hu⟩ hp
  have side (d : Int) (h0 : 1 ≤ d) (h1 : d ≤ 2) :
      D.Has (windowState pub start (4+j) (z+d)) := by
    obtain ⟨hp,hl,hu⟩ := guard_side_cell k n cut cb hn hk hj d h0 h1
    exact reads (4+j) (by omega) (z+d) ⟨hl,hu⟩ hp
  have hpre := preCell (prev (-1) (by norm_num) (by norm_num))
    (prev 0 (by norm_num) (by norm_num)) (prev 1 (by norm_num) (by norm_num))
    (prev 2 (by norm_num) (by norm_num)) (prev 3 (by norm_num) (by norm_num))
  have hs : D.Grow 30 (fun E => E.Has
      (fun x => befZ (stZ (pub x) (start x) (3+j)) z)) := by
    have line := preFn_line (fun x => stZ (pub x) (start x) (3+j)) z
    change preFn (windowState pub start (3+j) (z-1)) (windowState pub start (3+j) z)
      (windowState pub start (3+j) (z+1)) (windowState pub start (3+j) (z+2))
      (windowState pub start (3+j) (z+3)) = _ at line
    simpa only [add_zero, show z + -1 = z - 1 by omega, line] using hpre
  obtain ⟨D1, e1, c1, a⟩ := hs
  obtain ⟨D2, e2, c2, b⟩ := pubWire D1 (fun h => e1 (ext h)) (4+j) z
  obtain ⟨D3, e3, c3, h⟩ := xorPivot (e2 a) b
    (e2 (e1 (side 1 (by norm_num) (by norm_num)))) (e2 (e1 (side 2 (by norm_num) (by norm_num)))) (cb j)
  refine ⟨D3, fun h => e3 (e2 (e1 h)), by omega, ?_⟩
  have eq : (fun x => xor (xor (xor (xor (befZ (stZ (pub x) (start x) (3+j)) z) (cb j))
      (pub x (4+j) z)) (windowState pub start (4+j) (z+1) x))
      (windowState pub start (4+j) (z+2) x)) = (fun x => start x (ldZ cut (cntC cb) j)) := by
    funext x
    have hh := liftedGuard_pivot (pub x) (start x) cut (cntC cb) j (cb j) (realizes x)
    simpa only [z, windowState, Bool.xor_comm] using hh.symm
  rwa [eq] at h


theorem makeStartWindow (B : Bank inputs) (k r n : Nat) (cut : Int) (cb : Nat → Bool)
    (hn : 0 < n) (hk : 5 * n + 15 ≤ k) (hr : n + 4 ≤ r)
    (pub : Input inputs → Nat → Int → Bool) (start : Input inputs → Int → Bool)
    (zero : B.Has (fun _ => false))
    (pubWire : ∀ D, B.Ext D → ∀ s z, D.Grow 1 (fun E => E.Has (fun x => pub x s z)))
    (fixedWire : ∀ D, B.Ext D → ∀ z,
      ldZ cut (cntC cb) (n - 1) ≤ z → z < ldZ cut (cntC cb) (n - 1) + (k : Int) →
      (∀ j < n, ldZ cut (cntC cb) j ≠ z) → D.Grow 1 (fun E => E.Has (fun x => start x z)))
    (realizes : ∀ j < n, ∀ x,
      liftedGuard (pub x) (start x) cut (cntC cb) j = cb j) :
    let bottom := ldZ cut (cntC cb) (n - 1)
    B.Grow (k * (r + 1) * 48) (fun D => ∀ y : Int,
      bottom ≤ y → y < bottom + (k : Int) → D.Has (fun x => start x y)) := by
  let bottom := ldZ cut (cntC cb) (n - 1)
  let top := bottom + (k : Int) - 1
  have base (D : Bank inputs) (ext : B.Ext D) (p : Int) (plo : bottom ≤ p) (phi : p ≤ top)
      (reads : ∀ t < r+1, ∀ z, valid bottom top t z → p < z + loZ t →
        D.Has (windowState pub start t z)) :
      D.Grow 48 (fun E => E.Has (fun x => start x p)) := by
    by_cases fixed : ∀ j < n, ldZ cut (cntC cb) j ≠ p
    · exact (fixedWire D ext p plo (by unfold top at phi; omega) fixed).weaken (by decide) (fun _ q => q)
    · push_neg at fixed
      obtain ⟨j,hj,rfl⟩ := fixed
      exact pivotWire B D k r n cut cb hn hk hr pub start pubWire ext j hj (realizes j hj) reads
  have grid := growWindow B bottom top (r+1) 48 1 (by omega) (by decide)
    (fun _ => false) zero pub start pubWire base
  have hwidth : (top-bottom+1).toNat = k := by unfold top; omega
  rw [hwidth] at grid
  apply grid.weaken (le_refl _)
  intro E hE y hy1 hy2
  have hv : valid bottom top 0 y := by
    unfold valid
    simp [loZ, top]
    omega
  exact hE 0 (by omega) y hv


end PEqualNP.Outside.L_meta_25586_aux.exception

namespace PEqualNP.Outside.L_meta_25586_aux.exception

open PEqualNP.Outside.L_meta_25586_aux
open PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.Outside.L_meta_25586_aux.Guard502

theorem emitRowPublic {k : Nat} {B : Bank (k+k)} (hk : 0 < k)
    (ext : (Bank.empty (k+k)).Ext B)
    (cs : Nat → Nat) (s : Nat) (z : Int) :
    B.Grow 1 (fun E => E.Has (fun x =>
      xor (bits k (Name.row k x) (z + 3 - 2 * (s : Int)))
        (bits k (cs s) z))) :=
  Bank.xorConst (ext (Name.nameSig hk (fun i : Fin k => Fin.castAdd k i)
    (z + 3 - 2 * (s : Int)))) (bits k (cs s) z)

theorem emitFixedStart {inputs k : Nat} (B : Bank inputs) (seed : Nat)
    (start : (Fin inputs → Bool) → Int → Bool) (z : Int)
    (agrees : ∀ x, start x z = bits k seed z) :
    B.Grow 1 (fun E => E.Has (fun x => start x z)) := by
  simpa only [agrees] using B.const (bits k seed z)

end PEqualNP.Outside.L_meta_25586_aux.exception

namespace PEqualNP.Outside.L_meta_25586_aux.exception

open PEqualNP.Outside.L_meta_25582_aux PEqualNP.Outside.L_meta_25586_aux.cut
open PEqualNP.Outside.L_meta_25586_aux PEqualNP.Outside.L_meta_25586_aux.Builder
open PEqualNP.Outside.L_meta_25586_aux.Eval
open PEqualNP.Outside.L_meta_25586_aux.corpus PEqualNP.Outside.L_meta_25586_aux.coverage
open PEqualNP.Outside.L_meta_25586_aux.keypack PEqualNP.Outside.L_meta_25586_aux.Structural
open PEqualNP.Outside.L_meta_25586_aux.SlotIndex

private theorem physicalOff {k : Nat} (hk : 0 < k) {L a b : Int}
    (ha : L ≤ a) (h'a : a < L + (k : Int))
    (hb : L ≤ b) (h'b : b < L + (k : Int)) (hne : a ≠ b) :
    (a % (k : Int)).toNat ≠ (b % (k : Int)).toNat := by
  intro he
  have hk' : (0 : Int) < k := by omega
  have hu := Int.emod_nonneg a (ne_of_gt hk')
  have hv := Int.emod_nonneg b (ne_of_gt hk')
  have hs := congrArg Int.ofNat he
  change (↑((a % (k : Int)).toNat) : Int) = ↑((b % (k : Int)).toNat) at hs
  rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv] at hs
  rcases lt_or_gt_of_ne hne with hab|hba
  · exact int_mod_ne hk' hab (by omega) hs
  · exact int_mod_ne hk' hba (by omega) hs.symm


theorem makeExceptionalSlot (k r q n d : Nat)
    (hn : 0 < n) (hwidth : 5*n+15 ≤ k) (hnr : n+4 ≤ r) (hk0 : 0 < k)
    (B : Bank (k+k)) (code : Code n d) (free : Fin (2^(k-n)))
    (ext : (Bank.empty (k+k)).Ext B) (zero : B.Has (fun _ => false)) :
    B.Grow (192*(k+1)*(r+1)) (fun E => HasWord k E (fun x =>
      (exceptionalKeyFor k r q n d hn hwidth code free (rowFin k x)).val)) := by
  let cut := cutoff k r q
  let cb := codeBit code
  let L := ldZ cut (cntC cb) (n-1)
  let pub (x : NamesIn k) := rowPub k (rowFin k x).val (cst k)
  let lift (x : NamesIn k) := exceptionalStartFor k n d (pub x) cut hn hwidth code free
  let start (x : NamesIn k) := pz k (lift x).val
  have hpub (D : Bank (k+k)) (e : B.Ext D) (s : Nat) (z : Int) :
      D.Grow 1 (fun E => E.Has (fun x => pub x s z)) := by
    exact emitRowPublic hk0 (fun a => e (ext a)) (cst k) s z
  have hfixed (D : Bank (k+k)) (_ : B.Ext D) (z : Int)
      (hlo : L ≤ z) (hhi : z < L + (k : Int))
      (hoff : ∀ j < n, ldZ cut (cntC cb) j ≠ z) :
      D.Grow 1 (fun E => E.Has (fun x => start x z)) := by
    apply emitFixedStart D (seed (codePivot k n cut cb hn hwidth) free).val start z
    intro x
    apply (exceptionalStart_realizes k n d (pub x) cut hn hwidth code free).2
      ((z % (k : Int)).toNat) (toNat_lt (by omega) _)
    intro j hj
    obtain ⟨hleft,hright⟩ := guard_pivot_in_window k n cut cb hn hwidth hj
    exact physicalOff hk0 hleft hright hlo hhi (hoff j hj)
  have htr : ∀ j < n, ∀ x, liftedGuard (pub x) (start x) cut (cntC cb) j = cb j := by
    intro j hj x
    exact (exceptionalStart_realizes k n d (pub x) cut hn hwidth code free).1 j hj
  obtain ⟨D, e, costs, hs⟩ :=
    makeStartWindow B k r n cut cb hn hwidth hnr pub start zero hpub hfixed htr
  have hpacked := pack_hasWord hk0 L (fun z x => start x z) hs
  have hpackedEq : packPeriod k L (fun z x => start x z) = (fun x => (lift x).val) := by
    funext x
    exact pack_true hk0 L (fun z x => start x z) x (lift x).isLt
      (fun _ _ _ => rfl)
  rw [hpackedEq] at hpacked
  have rowWire : HasWord k D (fun x => (rowFin k x).val) := by
    intro z
    exact e (ext (Name.nameSig hk0 (fun i : Fin k => Fin.castAdd k i) z))
  obtain ⟨E, e', costs', ho⟩ := recover_hasWord hk0 rowWire hpacked
    (fun x => (rowFin k x).isLt) (fun x => (lift x).isLt)
  refine ⟨E, fun h => e' (e h), ?_, ho⟩
  have hbudget : k*(r+1)*48 + k*4 ≤ 192*(k+1)*(r+1) := by
    nlinarith [Nat.zero_le (k*r)]
  omega


end PEqualNP.Outside.L_meta_25586_aux.exception

open PEqualNP.Outside.L_meta_25586_aux.coverage
open PEqualNP.Outside.L_meta_25586_aux.OrdinaryCircuit
open PEqualNP.Outside.L_meta_25586_aux.exception
open PEqualNP.Outside.L_meta_25586_aux.Bounds

theorem PEqualNP.Outside.L_meta_25586 : (∀ (k r e q : Nat), 0 < q → 4 * r + 1 ≤ k → e + q + 4 ≤ r → k + e + 3 = 5 * r →
  let rot := fun (s word : Nat) =>
    ((word <<< (s % k)) ||| (word >>> (k - s % k))) % 2 ^ k
  let step := fun (word : Nat) =>
    (List.range k).foldl (fun acc i =>
      acc ||| ((xor (word.testBit i)
        (!(word.testBit ((i + 1) % k)) && word.testBit ((i + 2) % k))).toNat <<< i)) 0
  let constant := fun (j : Nat) => 3 ^ (k + j) % 2 ^ k
  let first := fun (rowKey rowName : Nat) =>
    (List.range r).foldl (fun rowState rowIndex =>
      step (rowState ^^^ rot 1 rowState ^^^ rot (k - 1) rowState) ^^^
        rot (2 * rowIndex) rowKey ^^^ constant (rowIndex + 1)) (rot 1 rowKey ^^^ rowName)
  let second := fun (colKey colName : Nat) =>
    (List.range r).foldl (fun colState colIndex =>
      step (colState ^^^ rot 2 colState ^^^ rot (k - 2) colState) ^^^
        rot (3 * (colIndex + 1) + 1) colKey ^^^ constant (r + (colIndex + 1)))
      (rot 3 colKey ^^^ colName)
  let h := (k + 1) / 2
  let graph : Fin (2 ^ k) → Fin (2 ^ k) → Bool := fun row col =>
    (List.range (2 ^ k)).any (fun w =>
      decide (first w row.val < 2 ^ (k - h)) && decide (second w col.val < 2 ^ (k - h)))
  let T := min r ((k + 5) / 5)
  let N := T - 4
  let D := e + q - 1
  let exceptions := 2 ^ (k - N) * (∑ j ∈ Finset.range (D + 1), Nat.choose N j)
  D < N →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (k + k) C ∧
    C.size ≤ 256 * (k + 1) * (r + 1) *
      (2 ^ (k - q) + exceptions) ∧
    ∀ bits : Fin (k + k) → Bool,
      C.eval (List.ofFn bits) = PEqualNP.Represents.adjFun (k := k) (l := k) graph bits) := by
  intro k r e q hq hk hr hbalance
  dsimp only
  intro hDN
  let n := traceLength k r
  have good : tolerance e q < traceLength k r := hDN
  obtain ⟨hn, hwidth, hrounds, hrange, _, _, _⟩ := trace_room hq good
  have hnr : n + 4 ≤ r := hrounds.trans_le hrange
  refine cover_to_circuit (n := n) hk hq hr hbalance hnr hn hwidth ?_ ?_
  · intro B s ext zero
    have h := makeOrdinarySlot k r e q (ordinaryBase k r q) s.val hq hk hbalance hr B ext zero
    have hcost : 80 * (k + 1) * (r + 1) ≤ 192 * (k + 1) * (r + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact h.weaken hcost (fun _ hslot => hslot)
  · intro B code free ext zero
    exact makeExceptionalSlot k r q n (e + q - 1) hn hwidth hnr (by omega)
      B code free ext zero
