/-
Finite steps for the five-bit supplement. The price is a count out of 64.
For odd slopes it is enough to compare the unit l with one translate
of l. The translation depends on the quadratic offset, not on l.
Only kernel evaluation is used in the finite tables.
-/
import Fifth

namespace FiveSharp

def price (b c : ℕ) := Fifth.score 1 (b % 32) (c % 32)

set_option maxHeartbeats 18000000 in
theorem mixed : ∀ b : Fin 8, ∀ c : Fin 32,
    Fifth.score 0 (2*b.val) c ≤ (if b.val = 3 ∨ b.val = 5 then 40 else 36) := by
  decide

set_option maxHeartbeats 26000000 in
theorem shift_table : ∀ i : Fin 16, ∀ j : Fin 32,
    let b := 2*i.val+1
    let c := j.val
    let t := price b c
    t + price (b+16) c = 64 ∧ t + price b (c+16) = 64 ∧
    t + price (b+8) (c+8) ≤ 72 ∧ t + price (b+8) (c+24) ≤ 72 ∧
    t + price (b+24) (c+8) ≤ 72 ∧ t + price (b+24) (c+24) ≤ 72 := by
  decide

/- Construction. On the same four parity cells compute the score
of A*u+B*v-A*B, retaining only the low four slope bits. -/
namespace Witness

def success (a b u v : ℕ) : ℕ :=
  if Fifth.bit (a*u + b*v + (32 - a*b%32)) = Fifth.bit (u*v) then 1 else 0

def line (a b u : ℕ) :=
  success a b u (a%2+0) +
  success a b u (a%2+2) +
  success a b u (a%2+4) +
  success a b u (a%2+6) +
  success a b u (a%2+8) +
  success a b u (a%2+10) +
  success a b u (a%2+12) +
  success a b u (a%2+14)
def actual (a b : ℕ) :=
  line a b (b%2+0) +
  line a b (b%2+2) +
  line a b (b%2+4) +
  line a b (b%2+6) +
  line a b (b%2+8) +
  line a b (b%2+10) +
  line a b (b%2+12) +
  line a b (b%2+14)

def slope (s z : ℕ) := (s^2+6*z^2)%16

def tag (a : ℕ) : ℕ :=
  if a%4 = 0 then 0 else if a = 6 ∨ a = 10 then 1
  else if a = 1 ∨ a = 15 then 2 else if a = 7 ∨ a = 9 then 3 else 4

def pts (i j : ℕ) : ℕ :=
  if i < 2 ∧ j < 2 then 36 else
  if i < 2 ∨ j < 2 then (if i = 1 ∨ j = 1 then 40 else 36)
  else if i = j then 32 else 40

theorem tag_range : ∀ s z : Fin 8, tag (slope s z) < 4 := by decide

def countLine (s k : ℕ) :=
  (if tag (slope s 0) = k then 1 else 0) +
  (if tag (slope s 1) = k then 1 else 0) +
  (if tag (slope s 2) = k then 1 else 0) +
  (if tag (slope s 3) = k then 1 else 0) +
  (if tag (slope s 4) = k then 1 else 0) +
  (if tag (slope s 5) = k then 1 else 0) +
  (if tag (slope s 6) = k then 1 else 0) +
  (if tag (slope s 7) = k then 1 else 0)
def count (k : ℕ) :=
  countLine 0 k + countLine 1 k + countLine 2 k + countLine 3 k + countLine 4 k + countLine 5 k + countLine 6 k + countLine 7 k

theorem uniform : ∀ k : Fin 4, count k = 16 := by decide

set_option maxHeartbeats 12000000 in
theorem score_table : ∀ a b : Fin 16, tag a < 4 → tag b < 4 →
    actual a b = pts (tag a) (tag b) := by decide

def weighted (i j : ℕ) := count i * count j * pts i j
def addLine (i : ℕ) := weighted i 0 + weighted i 1 + weighted i 2 + weighted i 3

theorem exact :
    (addLine 0 + addLine 1 + addLine 2 + addLine 3) * 64 = 37 * (64*64*64) := by
  decide

theorem matched : (36+38+38+36)*64 = 37*(4*64) := by decide

theorem decode (r c x y s p q z L M X Y U V : ℤ)
    (hr : r = M^2*U) (hc : c = L^2*V)
    (hx : x = Y^2*U) (hy : y = X^2*V)
    (hs : s = L*M) (hp : p = X*M) (hq : q = L*Y) (hz : z = X*Y) :
    r+c+6*x+6*y-s^2-6*p^2-6*q^2-36*z^2 =
      (M^2+6*Y^2)*U+(L^2+6*X^2)*V-(M^2+6*Y^2)*(L^2+6*X^2) := by
  rw [hr,hc,hx,hy,hs,hp,hq,hz]; ring

end Witness



/- A pair test instead of an exhaustive search over quadratic offsets. -/

theorem compare_rows (b c : ℕ) (hb : b%2 = 1) :
    price b c + price (b+16) c = 64 ∧ price b c + price b (c+16) = 64 ∧
    price b c + price (b+8) (c+8) ≤ 72 ∧ price b c + price (b+8) (c+24) ≤ 72 ∧
    price b c + price (b+24) (c+8) ≤ 72 ∧ price b c + price (b+24) (c+24) ≤ 72 := by
  have rows := shift_table ⟨b%32/2, by omega⟩ ⟨c%32,by omega⟩
  dsimp only at rows
  rw [show 2*(b%32/2)+1 = b%32 by omega] at rows
  simpa only [price, Nat.mod_add_mod, Nat.mod_mod] using rows

theorem eight (b c u v : ℕ) (hb : b%2 = 1) (hu : u%2 = 1) (hv : v%2 = 1) :
    price b c + price (b+8*u) (c+8*v) ≤ 72 := by
  obtain ⟨_, _, a, d, e, f⟩ := compare_rows b c hb
  have x : (b+8*u)%32 = (b+8)%32 ∨ (b+8*u)%32 = (b+24)%32 := by omega
  have y : (c+8*v)%32 = (c+8)%32 ∨ (c+8*v)%32 = (c+24)%32 := by omega
  unfold price at a d e f ⊢
  rcases x with h|h <;> rcases y with k|k <;> rw [h,k] <;> assumption

theorem sixteen (b c u v : ℕ) (hb : b%2 = 1) (h : (u+v)%2 = 1) :
    price b c + price (b+16*u) (c+16*v) = 64 := by
  obtain ⟨a, d, _⟩ := compare_rows b c hb
  unfold price at a d ⊢
  by_cases hx : u%2 = 1
  · rw [show (b+16*u)%32 = (b+16)%32 by omega,show (c+16*v)%32 = c%32 by omega]
    exact a
  · rw [show (b+16*u)%32 = b%32 by omega,show (c+16*v)%32 = (c+16)%32 by omega]
    exact d

def orbit (b H J K l : ℕ) := price (b*l^2) (H*l^2+J*l+K)

theorem odd_mul (b l : ℕ) (hl : l%2 = 1) : (b*l)%2 = b%2 := by
  rw [Nat.mul_mod,hl,mul_one,Nat.mod_mod]

theorem odd_square (b l : ℕ) (hb : b%2 = 1) (hl : l%2 = 1) : b*l^2%2 = 1 := by
  rw [sq, ← mul_assoc, odd_mul _ l hl, odd_mul _ l hl, hb]

theorem pair_shift (b H J K : ℕ) (hb : b%2 = 1) :
    ∃ d : Fin 16, ∀ l : ℕ, l%2 = 1 →
      orbit b H J K l + orbit b H J K (l+2*d.val) ≤ 72 := by
  by_cases hJ : J%2 = 1
  · refine ⟨8, fun l hl => ?_⟩
    change orbit b H J K l + orbit b H J K (l+16) ≤ 72
    unfold orbit
    rw [show b*(l+16)^2 = b*l^2+16*(2*(b*(l+8))) by ring,
        show H*(l+16)^2+J*(l+16)+K = H*l^2+J*l+K+16*(2*(H*(l+8))+J) by ring]
    rw [sixteen _ _ _ _ (odd_square b l hb hl) (by omega)]
    decide
  obtain ⟨j,rfl⟩ : ∃ j, J = 2*j := ⟨J/2,by omega⟩
  by_cases h : (H+j)%2 = 1
  · refine ⟨2, fun l hl => ?_⟩
    change orbit b H (2*j) K l + orbit b H (2*j) K (l+4) ≤ 72
    unfold orbit
    rw [show b*(l+4)^2 = b*l^2+8*(b*(l+2)) by ring,
        show H*(l+4)^2+2*j*(l+4)+K = H*l^2+2*j*l+K+8*(H*(l+2)+j) by ring]
    have r : (l+2)%2 = 1 := by omega
    apply eight _ _ _ _ (odd_square b l hb hl)
    · rw [odd_mul _ _ r,hb]
    · rw [Nat.add_mod,odd_mul _ _ r,← Nat.add_mod,h]
  · refine ⟨4, fun l hl => ?_⟩
    change orbit b H (2*j) K l + orbit b H (2*j) K (l+8) ≤ 72
    unfold orbit
    rw [show b*(l+8)^2 = b*l^2+16*(b*(l+4)) by ring,
        show H*(l+8)^2+2*j*(l+8)+K = H*l^2+2*j*l+K+16*(H*(l+4)+j) by ring]
    have r : (l+4)%2 = 1 := by omega
    have v := odd_mul H _ r
    have u := odd_mul b _ r
    rw [sixteen _ _ _ _ (odd_square b l hb hl) (by omega)]
    decide


theorem orbit_mod (b H J K l r : ℕ) (h : l ≡ r [MOD 32]) :
    orbit b H J K l = orbit b H J K r := by
  have s : b*l^2 ≡ b*r^2 [MOD 32] := (h.pow 2).mul_left b
  have t : H*l^2+J*l+K ≡ H*r^2+J*r+K [MOD 32] :=
    (((h.pow 2).mul_left H).add (h.mul_left J)).add_right K
  exact congrArg₂ (Fifth.score 1) s t

open Finset
theorem orbit_cap (b H J K : ℕ) (hb : b%2 = 1) :
    ∑ i : Fin 16, orbit b H J K (2*i.val+1) ≤ 576 := by
  obtain ⟨d,hd⟩ := pair_shift b H J K hb
  let p := fun i : Fin 16 => orbit b H J K (2*i.val+1)
  have link : ∀ i, p i + p (i+d) ≤ 72 := by
    intro i
    have m : 2*(i+d).val+1 ≡ 2*i.val+1+2*d.val [MOD 32] := by
      rw [Fin.val_add]
      unfold Nat.ModEq
      omega
    unfold p
    rw [orbit_mod _ _ _ _ _ _ m]
    exact hd _ (by omega)
  have eq : ∑ i, p (i+d) = ∑ i, p i := Equiv.sum_comp (Equiv.addRight d) p
  have r := sum_le_sum (s := (univ : Finset (Fin 16))) (fun i _ => link i)
  rw [sum_add_distrib,eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at r
  change ∑ i, p i ≤ 576
  omega


namespace Mixed

/- The goal after extracting a power k of two is k*F = ±12 (mod 32).
When an odd mixed coefficient remains, work on its two coordinates. -/

def win (k n : ℕ) : ℕ :=
  if k*n%32 = 12 ∨ k*n%32 = 20 then 1 else 0

def parity (k : ℕ) := if k = 4 then 1 else 0
def step (k : ℕ) := if k = 4 then 4 else 2
def allowed (k : ℕ) := k = 1 ∨ k = 2 ∨ k = 4

theorem miss (k n : ℕ) (hk : allowed k) (h : n%2 ≠ parity k) : win k n = 0 := by
  unfold win
  unfold parity at h
  rcases hk with rfl|rfl|rfl <;> split_ifs at * <;> omega

theorem turn (k n d a : ℕ) (hk : allowed k) (hd : d%2 = 1) :
    win k n + win k (n+step k*d+step k^2*a) ≤ 1 := by
  unfold win step
  rcases hk with rfl|rfl|rfl <;> norm_num <;> split_ifs <;> omega

/- A parity may carry weight two only at the unique stationary pair.
The coefficients of the two squares affect parity, not the gradient. -/
def charge (target n dx dy : ℕ) : ℕ :=
  if n%2 = target then (if dx%2 = 0 ∧ dy%2 = 0 then 2 else 1) else 0

theorem parity_square (a b n dx dy t : Fin 2) :
    charge t n dx dy + charge t (n.val+dx.val+a.val) dx (dy.val+1) +
      charge t (n.val+dy.val+b.val) (dx.val+1) dy +
      charge t (n.val+dx.val+a.val+dy.val+b.val+1) (dx.val+1) (dy.val+1) ≤ 4 := by
  decide +revert

theorem congr_charge {t n m x y u v : ℕ} (hn : n%2 = m%2)
    (hx : x%2 = u%2) (hy : y%2 = v%2) :
    charge t n x y = charge t m u v := by unfold charge; rw [hn,hx,hy]

theorem charge_bound (a b n dx dy z t : ℕ) (hz : z%2 = 1) (ht : t < 2) :
    charge t n dx dy + charge t (n+dx+a) (dx+2*a) (dy+z) +
    charge t (n+dy+b) (dx+z) (dy+2*b) +
    charge t (n+dx+a+dy+b+z) (dx+2*a+z) (dy+2*b+z) ≤ 4 := by
  have h := parity_square ⟨a%2, by omega⟩ ⟨b%2, by omega⟩ ⟨n%2, by omega⟩
    ⟨dx%2, by omega⟩ ⟨dy%2,by omega⟩ ⟨t,ht⟩
  dsimp only at h
  refine le_trans (le_of_eq ?_) h
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
    apply congr_charge <;> omega

def tiles (k n dx dy a b z : ℕ) :=
  let s := step k
  win k n + win k (n+s*dx+s^2*a) + win k (n+s*dy+s^2*b) +
    win k (n+s*dx+s^2*a+s*dy+s^2*b+s^2*z)

theorem tile_bound (k n dx dy a b z : ℕ) (hk : allowed k) :
    tiles k n dx dy a b z ≤ 2 * charge (parity k) n dx dy := by
  have hs : step k%2 = 0 := by unfold step; split <;> decide
  have ev (v : ℕ) : step k * v %2 = 0 := by
    rw [Nat.mul_mod,hs,zero_mul]; decide
  have es (v : ℕ) : step k ^ 2 * v %2 = 0 := by rw [sq,mul_assoc,ev]
  unfold tiles
  dsimp only
  by_cases h : n%2 = parity k
  · rw [charge, if_pos h]
    split
    · unfold win
      split_ifs <;> decide
    next h' =>
      by_cases hx : dx%2 = 1
      · have r := turn k n dx a hk hx
        have a1 := ev z
        have p := turn k (n+step k*dy+step k^2*b) (dx+step k*z) a hk (by omega)
        rw [show n+step k*dx+step k^2*a+step k*dy+step k^2*b+step k^2*z =
                 n+step k*dy+step k^2*b+step k*(dx+step k*z)+step k^2*a by ring]
        omega
      · have r := turn k n dy b hk (by omega)
        have a1 := ev z
        have p := turn k (n+step k*dx+step k^2*a) (dy+step k*z) b hk (by omega)
        rw [show n+step k*dx+step k^2*a+step k*dy+step k^2*b+step k^2*z =
                 n+step k*dx+step k^2*a+step k*(dy+step k*z)+step k^2*b by ring]
        omega
  · have p := ev dx
    have q := ev dy
    have u := es a
    have v := es b
    have w := es z
    rw [miss _ _ hk h,miss _ _ hk (by omega),miss _ _ hk (by omega),miss _ _ hk (by omega)]
    exact Nat.zero_le _

theorem mixed_square (k n dx dy a b z : ℕ) (hk : allowed k) (hz : z%2 = 1) :
    tiles k n dx dy a b z + tiles k (n+dx+a) (dx+2*a) (dy+z) a b z +
    tiles k (n+dy+b) (dx+z) (dy+2*b) a b z +
    tiles k (n+dx+a+dy+b+z) (dx+2*a+z) (dy+2*b+z) a b z ≤ 8 := by
  have h := charge_bound a b n dx dy z (parity k) hz (by unfold parity; split <;> decide)
  have w := tile_bound k n dx dy a b z hk
  have x := tile_bound k (n+dx+a) (dx+2*a) (dy+z) a b z hk
  have y := tile_bound k (n+dy+b) (dx+z) (dy+2*b) a b z hk
  have v := tile_bound k (n+dx+a+dy+b+z) (dx+2*a+z) (dy+2*b+z) a b z hk
  omega

end Mixed

end FiveSharp
