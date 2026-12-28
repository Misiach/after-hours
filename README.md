# After Hours: Gorilla Tutorial (WebXR, Meta Quest)

## Put it on itch.io
1. New project, Kind of project: **HTML**.
2. Upload `after-hours-quest.zip` and tick **This file will be played in the browser**.
3. Open the page in the Meta Quest Browser, press play, then **Enter VR**.
If Enter VR reports an error inside the itch page, the embed is blocking VR. Try the frame's fullscreen button or open the game frame in its own tab.

## Controls
| Action | Control |
|---|---|
| Move / jump | Push off floor, walls or objects with your hands |
| Go kart (hop in) | Right trigger drive, left trigger brake and reverse, turn the wheel with grip (or use the left stick) |
| Tear off a held monki head, hand, forearm or arm | yank it, or press the trigger while holding that piece |
| Flashlight on/off | trigger while holding it |
| Take the gun ammo out | other hand: grip the bottom of the held gun |
| Reload | push a Gun Ammo into the bottom of the gun |
| Settings (rain, volume, gore) | Y (left controller) |
| Punch | hold trigger and grip to make a fist, then swing |
| Your health | on your left wrist; Monker takes 10 per punch |
| Get out of a vehicle | A (right controller) |
| Snap turn (45°) | Flick the right thumbstick left or right |
| Item menu | B (right controller) |
| Pick category or item | Point right hand, right trigger |
| Fire gun | Trigger on the hand holding it |
| Knock over Monki | Grab, punch, shoot, or swing the sword or pillow |
| Shooting Monki | head or chest gets a big hole, a shot arm piece bursts; a holed head stays down |
| Pull off Monki's head or arms | Grab and yank hard, or hold two parts and pull apart |
| Monki getting up | Stands again after a few seconds, unless the head is off |
| Grab / throw any item | Hold grip near it (not the cart you sit in) |
| Move the cart | Shove or drag it; seated, push off a wall or floor |

## Make an APK
An APK made this way is a wrapper that loads the game from **your own HTTPS site**, so itch.io cannot be that site.
1. Host these files at the root of a domain you control (for example a `yourname.github.io` repository).
   You must be able to serve `/.well-known/assetlinks.json` from the domain root.
2. On a computer with Node.js 18+:
       npm install --global @meta-quest/bubblewrap-cli
       bubblewrap init --manifest=https://YOUR-SITE/manifest.webmanifest --metaquest
   Choose app mode **immersive** and pick a package name. Keep the keystore safe.
3. Add your key's fingerprint, then upload the generated `assetlinks.json` to `/.well-known/`:
       keytool -list -v -keystore android.keystore -alias android
       bubblewrap fingerprint add YOUR_SHA256
4. Build and install (Quest in Developer Mode):
       bubblewrap build
       adb install app-release-signed.apk
   Find it under **Unknown Sources**.
On GitHub Pages, add an empty `.nojekyll` file so `.well-known` is published.

Guide: https://developers.meta.com/horizon/documentation/web/pwa-packaging/

## Tuning (top of game.js)
`ARM` arm length, `JUMP` and `MAXSPD` jump strength, `SL` / `DROP` ramp size, `EYE` starting eye height.

## Public lobby
You join a shared school straight away: classrooms, library, cafeteria, gym and a basement. Press B to spawn things.

## Computer (next to where you spawn)
Touch the desk, or point at the screen and pull the right trigger. Point and trigger to type.
- **Change name:** shows above your head to other players.
- **Join private room:** everyone who types the same code (for example `ROEM`) is in the same room. Codes are not passwords: anyone who guesses one can join.
- **Public lobby:** back to everyone.

## Staff room (owner only)
It is at spawn, straight across from the computer, under the STAFF ONLY sign.
Open the game once on your headset with `#key=YOUR-SECRET-KEY` at the end of the address. It is remembered on that headset.
Do not put the key in your GitHub files or share that link. Inside, touch the red button to get the Foot Kart. Touch the yellow stand to put the Ban Hammer in your right hand;
touch it again or press A to put it away. It whacks Monkis and knocks other players flying (no damage, no banning).
A player list hangs above the computer at spawn.
A browser game cannot read Meta usernames, and someone who edits the code on their own device could get past this door.
- Needs internet, and a host that allows WebSockets (itch.io or your own site). Claude's page preview blocks it.
- Player and item positions are relayed through a free public MQTT broker (HiveMQ, with EMQX as backup). No accounts, chat, voice or names.
- Public brokers have no uptime or security guarantees; anyone who knows the topic can read or send positions. Use your own server before a real release.
- Change `TOPIC` in game.js to give your game its own lobby.
