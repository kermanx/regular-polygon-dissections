'use strict';
// Open the second exhibit on demand. Both sets of coordinates live in this file.
window.openExhibit = hash => {
  const advanced = ['#families','#10','#12','#bands','#cube','#align','#pattern'].includes(hash);
  const main = document.querySelector('.wrap');
  let frame = document.getElementById('exhibit');
  if (frame) frame.remove();
  main.hidden = advanced;
  if (!advanced) return false;
  stop();
  frame = document.createElement('iframe');
  frame.id = 'exhibit';
  frame.title = 'Compact dissections and dodecagon families';
  frame.style.cssText = 'position:fixed;inset:0;width:100%;height:100%;border:0;background:#faf9f5';
  frame.srcdoc = __EXHIBIT__.replace('__FRAGMENT__', hash);
  document.title = frame.title;
  document.body.appendChild(frame);
  return true;
};
